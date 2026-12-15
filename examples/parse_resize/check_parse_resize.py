"""Check the unchanged-size fast path and the active-export error path."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
resize = lib.client_resize_pinned
resize.argtypes = [c.py_object, c.c_char_p, c.py_object]
resize.restype = c.c_int


def fail(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


for payload in (b"", b"a", b"abc\0"):
    data = bytearray(payload)
    for preexisting in (False, True):
        if preexisting:
            held = memoryview(data)
        if data:
            fail(BufferError, resize, (data,), b"y*", data)
        else:
            assert resize((data,), b"y*", data) == 0
        assert data == payload
        if preexisting:
            fail(BufferError, data.append, 1)
            held.release()
        data.append(1)
        data.pop()

# Failed acquisition skips the resize. An unrelated exporter doesn't
# protect target, even when both happen to have the same byte content.
data = bytearray(b"abc")
fail(TypeError, resize, (object(),), b"y*", data)
assert data == b"abc"
other = bytearray(data)
assert resize((other,), b"y*", data) == 0
assert other == b"abc" and not data
other.append(1)
