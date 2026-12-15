"""Exercise special method dispatch, exact-type fast paths and escaping."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for name in ("repr", "str", "ascii", "bytes", "bytes_from", "bytearray_from", "format", "bytes_repr"):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [c.py_object]
    fn.restype = c.py_object
lib.client_format.argtypes = [c.py_object, c.py_object]
lib.client_bytes_repr.argtypes = [c.py_object, c.c_int]
null = c.py_object()


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls as error:
        return error
    raise AssertionError(f"expected {cls.__name__}")


assert lib.client_str(null) == lib.client_repr(null) == lib.client_ascii(null) == "<NULL>"
assert lib.client_bytes(null) == b"<NULL>"
text = "exact string 🐍"
assert lib.client_str(text) is text
assert lib.client_format(text, null) is text
assert lib.client_format(text, "") is text
assert lib.client_format(123, null) == "123"
assert lib.client_format(123, "04x") == "007b"
fails(SystemError, lib.client_format, 123, None)
raw = b"exact bytes"
assert lib.client_bytes(raw) is raw and lib.client_bytes_from(raw) is raw
fails(TypeError, lib.client_bytes, 3)
fails(TypeError, lib.client_bytes_from, 3)
assert lib.client_bytearray_from(3) == bytearray(3)

events = []


class Special:
    def __repr__(self):
        events.append("repr")
        return "a\0\n\x7f\x80\xff\u0100\ud800\uffff\U00010000🐍"

    def __str__(self):
        events.append("str")
        return "special"

    def __format__(self, spec):
        events.append(("format", spec))
        return "format:" + spec

    def __bytes__(self):
        events.append("bytes")
        return b"custom"

    def __iter__(self):
        events.append("iter")
        return iter((0, 255))


obj = Special()
assert lib.client_ascii(obj) == "a\0\n\x7f" + r"\x80\xff\u0100\ud800\uffff\U00010000\U0001f40d"
assert lib.client_str(obj) == "special"
assert lib.client_format(obj, null) == "format:"
assert lib.client_format(obj, "x") == "format:x"
assert lib.client_bytes(obj) == b"custom"
assert lib.client_bytes_from(obj) == b"\0\xff"
assert lib.client_bytearray_from(obj) == bytearray([0, 255])
assert events == ["repr", "str", ("format", ""), ("format", "x"), "bytes", "iter", "iter"]


class Invalid:
    def __repr__(self, *args):
        return 42

    __str__ = __format__ = __bytes__ = __repr__


failure = RuntimeError("callback failed")


class Broken:
    def __repr__(self, *args):
        raise failure

    __str__ = __format__ = __bytes__ = __repr__


for fn in (lib.client_repr, lib.client_ascii, lib.client_str, lib.client_format, lib.client_bytes):
    extra = ("",) if fn is lib.client_format else ()
    fails(TypeError, fn, Invalid(), *extra)
    assert fails(RuntimeError, fn, Broken(), *extra) is failure

for data in (b"", b"'", b"\"'", b"\0\t\n\r\\", bytes(range(256))):
    assert lib.client_bytes_repr(data, 1) == repr(data)
    assert lib.client_bytes_repr(data, -1) == repr(data)
assert lib.client_bytes_repr(b"'", 0) == r"b'\''"
