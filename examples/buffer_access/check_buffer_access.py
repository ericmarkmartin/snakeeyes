"""Request and release real exports, including a Python-implemented exporter."""
import ctypes as c
import gc
import sys
import weakref
from array import array

lib = c.PyDLL(sys.argv[1])
ss, integer, ptr = c.c_ssize_t, c.c_int, c.c_void_p
vector = c.POINTER(ss)


class Buffer(c.Structure):
    _fields_ = [
        ("buf", ptr), ("obj", ptr), ("len", ss), ("itemsize", ss),
        ("readonly", integer), ("ndim", integer), ("format", ptr),
        ("shape", vector), ("strides", vector), ("suboffsets", vector),
        ("internal", ptr),
    ]


def bind(name, result, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, args
    return f


def fails(error, f, *args):
    try:
        f(*args)
    except error:
        return
    raise AssertionError(f)


view = c.POINTER(Buffer)
get = bind("client_acquire", integer, c.py_object, view, integer)
release = bind("client_release", None, view)
fill = bind("client_fill", integer, view, ptr, ptr, ss, integer, integer)
size = bind("client_size", ss, c.py_object, view)
stack_size = bind("client_stack_size", ss, c.py_object)
v = Buffer()
for data in (b"abc", b"", bytearray(b"abc"), bytearray()):
    readonly = isinstance(data, bytes)
    for flags in (0, 1, 8, 12, 24, 28, 56, 88, 152, 280, 284, 285):
        if readonly and flags & 1:
            fails(BufferError, get, data, v, flags)
            continue
        assert get(data, v, flags) == 0
        try:
            assert v.obj == id(data) and v.readonly == readonly
            assert v.len == len(data) and v.itemsize == v.ndim == 1
            assert c.string_at(v.buf, v.len) == data
            assert bool(v.format) == bool(flags & 4)
            if v.format:
                assert c.string_at(v.format) == b"B"
            shape, strides = flags & 8, flags & 24 == 24
            assert bool(v.shape) == bool(shape) and bool(v.strides) == strides
            if shape:
                assert c.addressof(v.shape.contents) == c.addressof(v) + Buffer.len.offset
                assert v.shape[0] == len(data)
            if strides:
                assert c.addressof(v.strides.contents) == c.addressof(v) + Buffer.itemsize.offset
                assert v.strides[0] == 1
            assert not v.suboffsets and not v.internal
        finally:
            release(v)
        assert v.obj is None

data = bytearray(b"abc")
other = Buffer()
assert get(data, v, 0) == get(data, other, 1) == 0
assert other.buf == v.buf
c.c_ubyte.from_address(other.buf).value = 65
assert data == b"Abc" and c.string_at(v.buf, 3) == data
release(other)
fails(BufferError, data.append, 1)
release(v)
data.append(1)

# A simple request counts bytes even when itemsize > 1.
words = array("I", range(4))
assert size(memoryview(words), v) == stack_size(words) == 4 * words.itemsize
reverse = memoryview(data)[::-1]
fails(BufferError, size, reverse, v)
fails(BufferError, stack_size, reverse)
assert get(reverse, v, 284) == 0
assert v.obj == id(reverse) and v.strides[0] == -1
release(v)
reverse.release()

raw = (c.c_ubyte * 3)(10, 11, 12)
assert fill(v, None, raw, 3, 1, 284) == 0
assert v.obj is None and v.readonly and v.shape[0] == 3 and v.strides[0] == 1
assert v.buf == c.addressof(raw) and c.string_at(v.format) == b"B"

# Failure does not license a release. On this CPython the field may
# still contain the old value. The sentinel does not own a reference.
v.obj = id(raw)
fails(BufferError, fill, v, None, raw, 3, 1, 1)
assert v.obj == id(raw)
for mode in (256, 512):
    fails(SystemError, fill, v, None, raw, 3, 0, mode)
    fails(SystemError, get, data, v, mode)
    assert v.obj == id(raw)
fails(TypeError, get, object(), v, 0)
assert v.obj == id(raw)
v.obj = None

events = []


class Provider:
    def __init__(self):
        self.data = b"initial"

    def __buffer__(self, flags):
        events.append(("get", flags))
        return memoryview(self.data)

    def __release_buffer__(self, buffer):
        events.append(("release", bytes(buffer)))
        self.data = b"changed during release"


provider = Provider()
assert size(provider, v) == 7 and v.obj is None
assert provider.data == b"changed during release"
assert events == [("get", 0), ("release", b"initial")]
ref = weakref.ref(provider)
assert get(provider, v, 284) == 0
assert v.obj is not None and v.obj != id(provider)
del provider
gc.collect()
assert ref() is not None
release(v)
gc.collect()
assert ref() is None and v.obj is None
assert events[-2:] == [("get", 284), ("release", b"changed during release")]


class Reject:
    def __buffer__(self, flags):
        events.append("reject")
        raise ValueError("rejected")

    def __release_buffer__(self, buffer):
        events.append("unexpected release")


fails(ValueError, size, Reject(), v)
assert events[-1] == "reject"
