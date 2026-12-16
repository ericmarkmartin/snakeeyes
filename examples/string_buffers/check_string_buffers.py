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
copy_first = bind("copy_first", c.c_char_p, size, result=c.c_int)
bytes_size = bind("bytes_size", obj, c.POINTER(ptr), c.POINTER(size), result=c.c_int)
utf8 = bind("utf8", obj, c.POINTER(size))
utf8_size = bind("utf8_size", obj, result=size)
array_first = bind("array_first", ptr, size, result=c.c_int)
array_zero = bind("array_zero", ptr, size, result=obj)
first = bind("first", obj, result=c.c_ubyte)
zero_first = bind("zero_first", obj, result=None)


class BytesSubclass(bytes):
    def __bytes__(self):
        raise AssertionError("a bytes view must use its stored data")

    def __len__(self):
        raise AssertionError("a bytes view must use its stored size")


for raw in [b"", b"a", b"\0", b"\0\0", b"a\0b", b"\xff\x80", b"123456", b"1234567",
            b"12345678", bytes(range(256)), *(bytes([c]) + b"\0suffix" for c in range(256))]:
    assert copy_first(raw, len(raw)) == (raw[0] if raw else 0)
    source = c.create_string_buffer(raw)
    for n in range(len(raw) + 1):
        assert array_first(source, n) == (raw[0] if n else 0)
        result = array_zero(source, n)
        assert type(result) is bytearray
        assert result == (b"\0" + raw[1:n] if n else b"")
        assert source.raw == raw + b"\0"
        result.append(1)
        assert source.raw == raw + b"\0"
assert array_first(None, 0) == 0
empty = array_zero(None, 0)
assert empty == bytearray() and empty is not array_zero(None, 0)
fails(SystemError, copy_first, b"", -1)
for function in (array_first, array_zero):
    fails(SystemError, function, None, -1)
    fails(SystemError, function, None, -sys.maxsize - 1)
    fails(MemoryError, function, None, sys.maxsize)

for data in [b"", b"a", b"\0", b"a\0b", b"\xff\x80", BytesSubclass(b"sub"),
             BytesSubclass(b"\0nul"), BytesSubclass(b"trailing\0")]:
    length = bytes.__len__(data)
    p = as_bytes(data)
    assert p and c.string_at(p, length + 1) == data + b"\0"
    buf, n = ptr(1), size(-1)
    assert bytes_size(data, buf, n) == 0 and buf.value == p and n.value == length
    buf.value = 1
    if 0 in data:
        fails(ValueError, bytes_size, data, buf, None)
    else:
        assert bytes_size(data, buf, None) == 0
    assert buf.value == p  # even the embedded NUL failure writes the pointer
    n.value = 42
    fails(SystemError, bytes_size, data, None, n)
    assert n.value == 42

    data = data[:]
    value = bytearray(data)
    p = as_array(value)
    assert p and c.string_at(p, len(data) + 1) == data + b"\0"
    assert first(value) == (data[0] if data else 0)
    if value:
        zero_first(value)
        assert value == b"\0" + data[1:] and as_array(value) == p
        assert c.string_at(p, len(data) + 1) == value + b"\0"
    value.extend(b"more")  # the pointer is no longer used

class ArraySubclass(bytearray):
    def __len__(self):
        raise AssertionError("the direct bytearray view reads ob_size")

    def __getitem__(self, index):
        raise AssertionError("the first byte comes from ob_start")


# Empty arrays share the global terminator, including an empty subclass.
empty, another = bytearray(), ArraySubclass()
assert as_array(empty) == as_array(another) and first(another) == 0

for cls in (bytearray, ArraySubclass):
    value = cls(b"prefix\xff\x80\0logical-data")
    start = as_array(value)
    del value[:6]
    # This pinned implementation can advance ob_start in the allocation.
    assert as_array(value) == start + 6
    assert first(value) == 255
    with memoryview(value) as first_view:
        with memoryview(value) as second_view:
            zero_first(value)
            assert first_view[0] == second_view[0] == first(value) == 0
            assert bytes(second_view) == b"\0\x80\0logical-data"
            fails(BufferError, value.append, 42)
        fails(BufferError, value.append, 42)
    value.append(42)
    assert bytes(value) == b"\0\x80\0logical-data*"


for value in [bytearray(), "abc", None]:
    buf, n = ptr(1), size(23)
    fails(SystemError, bytes_size, value, None, n)
    assert n.value == 23  # missing output is diagnosed before type
    fails(TypeError, as_bytes, value)
    fails(TypeError, bytes_size, value, buf, n)
    assert buf.value == 1 and n.value == 23

class TextSubclass(str):
    def __len__(self):
        raise AssertionError("UTF-8 export must use stored lengths")

    def encode(self, *args, **kwargs):
        raise AssertionError("UTF-8 export must use the backing storage")


# Subclasses can carry an out-of-line cache even for pure ASCII.
# Cross the byte-writer's small-buffer boundary with two-byte UTF-8.
for value in ["", "ascii", "à\0☃", "🐍", "\0\0", TextSubclass(""),
              TextSubclass("ascii\0tail"), TextSubclass("λ\0🐍"),
              *("é" * 255 + end for end in ("a", "é", "☃"))]:
    data = str.encode(value, "utf8")
    n = size(-9)
    p = utf8(value, n)
    assert p and n.value == len(data)
    assert c.string_at(p, n.value + 1) == data + b"\0"
    assert utf8(value, None) == p and utf8_size(value) == len(data)

# Cover all one-byte code points and both sides of the 512-byte
# reservation boundary. Encode a different object for the oracle.
for raw in (bytes(range(256)), bytes(range(255, -1, -1)), b"\xff" * 256, b"\xff" * 257):
    for cls in (str, TextSubclass):
        value = cls(raw.decode("latin1"))
        n = size(-9)
        p = utf8(value, n)
        expected = raw.decode("latin1").encode("utf8")
        assert p and n.value == len(expected)
        assert c.string_at(p, n.value + 1) == expected + b"\0"
        assert utf8(value, None) == p and utf8_size(value) == n.value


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
