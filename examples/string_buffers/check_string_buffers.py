"""Check data, terminators, error writes, cache identity and mutation."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, size = c.py_object, c.c_void_p, c.c_ssize_t


def bind(name, *args, result=ptr):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls:
        return
    raise AssertionError((cls, fn, args))


as_bytes = bind("bytes", obj)
as_array = bind("array", obj)
bytes_size = bind("bytes_size", obj, c.POINTER(ptr), c.POINTER(size), result=c.c_int)
utf8 = bind("utf8", obj, c.POINTER(size))
utf8_size = bind("utf8_size", obj, result=size)
first = bind("first", obj, result=c.c_ubyte)
zero_first = bind("zero_first", obj, result=None)


class BytesSubclass(bytes):
    pass


for data in [b"", b"a", b"\0", b"a\0b", b"\xff\x80", BytesSubclass(b"sub")]:
    p = as_bytes(data)
    assert p and c.string_at(p, len(data) + 1) == data + b"\0"
    buf, n = ptr(1), size(-1)
    assert bytes_size(data, buf, n) == 0 and buf.value == p and n.value == len(data)
    buf.value = 1
    if 0 in data:
        fails(ValueError, bytes_size, data, buf, None)
    else:
        assert bytes_size(data, buf, None) == 0
    assert buf.value == p  # even the embedded NUL failure writes the pointer
    n.value = 42
    fails(SystemError, bytes_size, data, None, n)
    assert n.value == 42

    value = bytearray(data)
    p = as_array(value)
    assert p and c.string_at(p, len(data) + 1) == data + b"\0"
    assert first(value) == (data[0] if data else 0)
    if value:
        zero_first(value)
        assert value == b"\0" + data[1:] and as_array(value) == p
        assert c.string_at(p, len(data) + 1) == value + b"\0"
    value.extend(b"more")  # the pointer is no longer used

for value in [bytearray(), "abc", None]:
    buf, n = ptr(1), size(23)
    fails(TypeError, as_bytes, value)
    fails(TypeError, bytes_size, value, buf, n)
    assert buf.value == 1 and n.value == 23

for value in ["", "ascii", "à\0☃", "🐍", "\0\0"]:
    data = value.encode("utf8")
    n = size(-9)
    p = utf8(value, n)
    assert p and n.value == len(data)
    assert c.string_at(p, n.value + 1) == data + b"\0"
    assert utf8(value, None) == p and utf8_size(value) == len(data)

for value, cls in [("a\ud800", UnicodeEncodeError), ("\udfff", UnicodeEncodeError),
                   (b"abc", TypeError), (None, TypeError)]:
    n = size(42)
    fails(cls, utf8, value, n)
    assert n.value == -1
    fails(cls, utf8, value, None)
    fails(cls, utf8_size, value)


# CPython retains the bytes selected by a substitute "strict" handler.
# A later handler change does not flush that object's cached bytes.
saved = codecs.lookup_error("strict")
events = []


def substitute(error):
    events.append((type(error), error.start))
    return "?", error.end


value = "x" + chr(0xD823)
n = size(42)
try:
    codecs.register_error("strict", substitute)
    cached = utf8(value, n)
    assert n.value == 2 and c.string_at(cached, 3) == b"x?\0"
    assert events == [(UnicodeEncodeError, 1)]
finally:
    codecs.register_error("strict", saved)
assert utf8(value, None) == cached and utf8_size(value) == 2
assert value.encode("utf8") == b"x?"
equal = c.pythonapi.PyUnicode_EqualToUTF8
equal.argtypes, equal.restype = [obj, c.c_char_p], c.c_int
sized = c.pythonapi.PyUnicode_EqualToUTF8AndSize
sized.argtypes, sized.restype = [obj, c.c_char_p, size], c.c_int
assert equal(value, b"x?") == sized(value, b"x?", 2) == 1
fresh = "x" + chr(0xD823)
assert fresh == value and fresh is not value
assert equal(fresh, b"x?") == sized(fresh, b"x?", 2) == 0
fails(UnicodeEncodeError, utf8, fresh, None)
