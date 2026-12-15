"""Observe acquisition, field reads, release and rollback on the pinned ABI."""
import ctypes as c
import sys

ptr, size, integer = c.c_void_p, c.c_ssize_t, c.c_int
lib = c.PyDLL(sys.argv[1])


class Buffer(c.Structure):
    _fields_ = [
        ("buf", ptr), ("obj", ptr), ("len", size), ("itemsize", size),
        ("readonly", integer), ("ndim", integer), ("format", ptr),
        ("shape", ptr), ("strides", ptr), ("suboffsets", ptr), ("internal", ptr),
    ]


def bind(fn, result, *args):
    fn.argtypes, fn.restype = args, result
    return fn


def fail(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


slot = c.POINTER(Buffer)
prefix = c.py_object, c.c_char_p
export = bind(lib.client_export, integer, *prefix, slot)
measure = bind(lib.client_export_size, size, *prefix, slot)
pair = bind(lib.client_views, integer, *prefix, slot, slot)
three = bind(lib.client_three_views, integer, *prefix, slot, slot, slot)
release = bind(c.pythonapi.PyBuffer_Release, None, slot)
utf8 = bind(c.pythonapi.PyUnicode_AsUTF8AndSize, ptr, c.py_object, ptr)

a, b, d = Buffer(), Buffer(), Buffer()
buf = bytearray(b"abc\x00")
assert export((buf,), b"y*", a) == 1
assert a.obj == id(buf) and not a.readonly and a.len == len(buf)
fail(BufferError, buf.append, 0)
release(a)
assert a.obj is None
buf.append(0)
assert measure((buf,), b"y*", a) == len(buf) and a.obj is None
buf.pop()
assert measure((b"a\0b",), b"y*", a) == 3 and a.obj is None
for bad in ("text", object(), 1, None):
    fail(TypeError, measure, (bad,), b"y*", a)
fail(BufferError, measure, (memoryview(buf)[::2],), b"y*", a)

# Each request creates a separate obligation, even with a single exporter.
assert three((buf, buf, buf), b"s*y*w*", a, b, d) == 1
assert a.obj == b.obj == d.obj == id(buf) and a.buf == b.buf == d.buf
assert not d.readonly
for view in (b, a, d):
    fail(BufferError, buf.append, 0)
    release(view)
    assert view.obj is None
buf.append(0)

d.len = 17
assert three((None, buf), b"z*y*|w*", a, b, d) == 1
assert a.obj is None and a.buf is None and a.len == 0 and a.readonly
assert a.itemsize == a.ndim == 1 and not (a.format or a.shape or a.strides)
assert d.len == 17 and b.obj == id(buf)
release(a)
release(b)

for s in ("", "x\0\u00e9", "\U0001f40d"):
    for fmt in (b"s*w*", b"z*w*"):
        assert pair((s, buf), fmt, a, b) == 1
        assert a.obj == id(s) and a.buf == utf8(s, None) and a.readonly
        assert a.len == len(s.encode()) and c.string_at(a.buf, a.len) == s.encode()
        release(b)
        release(a)
fail(UnicodeEncodeError, pair, ("\ud800", buf), b"s*w*", a, b)
fail(TypeError, pair, (None, buf), b"s*w*", a, b)
fail(TypeError, pair, (buf, bytes(buf)), b"s*w*", a, b)
assert a.obj is None
buf.append(0)

events = []


class Exporter:
    def __init__(self, label):
        self.label = label

    def __buffer__(self, flags):
        events.append(("get", self.label, flags))
        return memoryview(buf)

    def __release_buffer__(self, view):
        events.append(("release", self.label))


class Reject:
    def __buffer__(self, flags):
        events.append(("reject", flags))
        raise ValueError("export refused")


# The view may name a different provider, with its own callback.
x, y = Exporter("x"), Exporter("y")
assert export((x,), b"y*", a) == 1 and a.obj != id(x)
assert events == [("get", "x", 0)]
release(a)
assert events.pop() == ("release", "x")
events.clear()
fail(ValueError, measure, (Reject(),), b"y*", a)
assert events == [("reject", 0)]
events.clear()
fail(TypeError, three, (x, y, Reject()), b"s*y*w*", a, b, d)
assert a.obj is b.obj is None
assert events == [
    ("get", "x", 0), ("get", "y", 0), ("reject", 1),
    ("release", "x"), ("release", "y"),
]
buf.append(0)
events.clear()
fail(ValueError, three, (x, Reject(), y), b"z*y*w*", a, b, d)
assert events == [("get", "x", 0), ("reject", 0), ("release", "x")]
assert a.obj is None
buf.append(0)
events.clear()
fail(TypeError, three, (x, y), b"s*y*w*", a, b, d)
assert not events
