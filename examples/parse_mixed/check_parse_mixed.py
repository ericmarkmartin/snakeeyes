"""Exercise truth callbacks while earlier parser outputs are still live."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, size, integer = c.c_void_p, c.c_ssize_t, c.c_int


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


prefix = c.py_object, c.c_char_p
slot, word = c.POINTER(Buffer), c.POINTER(integer)
plain = bind(lib.client_view_predicate, integer, *prefix, slot, word)
run = bind(lib.client_pinned_truth, integer, *prefix, slot)
guard = bind(lib.client_checked_view, integer, *prefix, c.py_object, c.POINTER(ptr), slot, word)
copy = bind(lib.client_encoded_view, integer, *prefix, c.c_char_p,
            c.POINTER(ptr), c.POINTER(size), slot, word)
release = bind(c.pythonapi.PyBuffer_Release, None, slot)
free = bind(c.pythonapi.PyMem_Free, None, ptr)

data = bytearray(b"initial")
events = []


class Predicate:
    def __init__(self, answer):
        self.answer = answer

    def __bool__(self):
        events.append("test")
        # A simple view blocks resizing. It does not freeze the bytes.
        data[0] = ord("A")
        if self.answer is None:
            data.append(1)
            raise AssertionError("the view should still be active")
        fail(BufferError, data.append, 1)
        return self.answer


class Source:
    def __buffer__(self, flags):
        events.append(("get", flags))
        return memoryview(data)

    def __release_buffer__(self, view):
        events.append(("release", view[0]))
        data[0] = ord("B")


v = Buffer()
for provider in (data, Source()):
    for answer in (True, False, None):
        events.clear()
        test = Predicate(answer)
        if answer is None:
            fail(BufferError, run, (provider, test), b"s*p", v)
        else:
            assert run((provider, test), b"s*p", v) == int(answer)
        assert v.obj is None
        if provider is data:
            assert events == ["test"] and data[0] == ord("A")
        else:
            assert events == [("get", 0), "test", ("release", ord("A"))]
            assert data[0] == ord("B")
        data.append(2)
events.clear()
fail(TypeError, run, (object(), Predicate(True)), b"s*p", v)
assert events == []

res = integer(17)
assert plain((data,), b"s*|p", v, res) == 1 and res.value == 17 and v.obj == id(data)
fail(BufferError, data.append, 1)
release(v)
assert plain((None, False), b"z*p", v, res) == 1 and res.value == 0 and v.obj is None
release(v)
assert run(("hello", 1), b"s*p", v) == 1 and v.obj is None

item = object()
p = ptr(99)
res.value = 17
fail(TypeError, guard, (item, Source(), Predicate(True)), b"O!s*p", int, p, v, res)
assert p.value == 99 and res.value == 17 and not events
fail(BufferError, guard, (item, Source(), Predicate(None)), b"O!s*p", object, p, v, res)
assert p.value == id(item) and v.obj is None and res.value == 17
data.append(2)
assert guard((item, data, Predicate(False)), b"O!s*p", object, p, v, res) == 1
assert p.value == id(item) and v.obj == id(data) and res.value == 0
release(v)

for supplied in (True, False):
    block = c.create_string_buffer(b"++++++")
    p = ptr(c.addressof(block) if supplied else None)
    n, res = size(6), integer(17)
    fail(BufferError, copy, (b"x\0y", Source(), Predicate(None)), b"et#s*p",
         None, p, n, v, res)
    assert n.value == 3 and res.value == 17 and v.obj is None
    if supplied:
        assert p.value == c.addressof(block) and block.raw == b"x\0y\0++\0"
    else:
        assert p.value is None
    data.append(3)

p, n = ptr(), size(-1)
assert copy(("é", data, Predicate(True)), b"es#s*p", None, p, n, v, res) == 1
try:
    assert n.value == 2 and c.string_at(p.value, 3) == b"\xc3\xa9\0"
    assert v.obj == id(data) and res.value == 1
finally:
    release(v)
    free(p)

# Nested failures must release the child while the earlier view is
# still active. Only the outer conversion owns the cleanup list.
class LookupFailure(Exception):
    def __del__(self):
        events.append("clear")


class Unavailable:
    def __len__(self):
        return 1

    def __getitem__(self, index):
        events.append(("get item", index))
        raise LookupFailure()

    def __del__(self):
        fail(BufferError, data.append, 0)
        events.append("drop child")


class ViewThenChild:
    def __len__(self):
        return 2

    def __getitem__(self, index):
        return Source() if index == 0 else Unavailable()


events.clear()
res.value = 91
fail(TypeError, plain, (ViewThenChild(),), b"(s*(p))", v, res)
assert [e[0] if isinstance(e, tuple) else e for e in events] == [
    "get", "get item", "clear", "drop child", "release"
], events
assert v.obj is None and res.value == 91
data.append(4)

for result in [False, True, None]:
    events.clear()
    res.value = 91
    nested = ([Source(), [Predicate(result)]],)
    if result is None:
        fail(BufferError, plain, nested, b"(s*(p))", v, res)
        assert res.value == 91
    else:
        assert plain(nested, b"(s*(p))", v, res) == 1
        assert res.value == int(result) and v.obj
        fail(BufferError, data.append, 0)
        release(v)
    assert events == [("get", 0), "test", ("release", ord("A"))]
    assert v.obj is None
    data.append(5)
