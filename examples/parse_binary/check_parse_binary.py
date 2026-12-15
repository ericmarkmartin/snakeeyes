"""Observe the pointer written by the y and y# branches of getargs.c."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
size = c.c_ssize_t
plain = lib.client_binary
counted = lib.client_counted_binary
plain.argtypes = [c.py_object, c.c_char_p, c.POINTER(ptr)]
counted.argtypes = [*plain.argtypes, c.POINTER(size)]
as_bytes = c.pythonapi.PyBytes_AsString
as_bytes.argtypes = [c.py_object]
as_bytes.restype = ptr


def fail(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


class Bytes(bytes):
    def __len__(self):
        raise AssertionError("called __len__")


for value in (b"", b"ok", b"\xff", b"\0", b"\0\0", b"x\0y", Bytes(b"end\0")):
    p, n = ptr(17), size(17)
    if b"\x00" in value:
        fail(ValueError, plain, (value,), b"y", p)
    else:
        assert plain((value,), b"y", p) == 1
    # A late embedded-zero error still publishes the borrowed pointer.
    assert p.value == as_bytes(value)
    p.value = 17
    assert counted((value,), b"y#:binary", p, n) == 1
    assert p.value == as_bytes(value) and n.value == bytes.__len__(value)
    assert c.string_at(p.value, n.value) == value

for bad in (None, "str", bytearray(b"ab"), memoryview(b"x"), 20):
    p, n = ptr(17), size(17)
    fail(TypeError, plain, (bad,), b"y", p)
    assert p.value is None
    p.value = 17
    fail(TypeError, counted, (bad,), b"y#", p, n)
    assert p.value is None and n.value == 17

p, n = ptr(17), size(17)
assert counted((), b"|y#", p, n) == 1 and p.value == n.value == 17
fail(TypeError, counted, (), b"y#", p, n)
assert p.value == n.value == 17
