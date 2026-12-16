"""Exercise the C search APIs against independent Python-level operations."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, integer, size, char, buf = c.py_object, c.c_int, c.c_ssize_t, c.c_uint32, c.c_char_p


def bind(name, args, result):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


read = bind("read", [obj, size], char)
ordinal = bind("ordinal", [integer], obj)
ascii_identity = bind("ascii_identity", [c.c_ubyte], integer)
substring = bind("substring", [obj, size, size], obj)
concat = bind("concat", [obj, obj], obj)
convert = bind("from_object", [obj], obj)
compare = bind("compare", [obj, obj], integer)
contains = bind("contains", [obj, obj], integer)
identifier = bind("identifier", [obj], integer)
ascii_cmp = bind("compare_ascii", [obj, buf], integer)
equal = bind("equal_utf8", [obj, buf], integer)
sized = bind("equal_size", [obj, buf, size], integer)
find = bind("find", [obj, obj, size, size, integer], size)
find_char = bind("find_char", [obj, char, size, size, integer], size)
tail = bind("tailmatch", [obj, obj, size, size, integer], size)
count = bind("count", [obj, obj, size, size], size)

# The generated client releases both references on a cache hit.
for value in range(128):
    assert ascii_identity(value) == 1
for value in (128, 194, 237, 255):
    try:
        ascii_identity(value)
    except UnicodeDecodeError as error:
        assert error.object == bytes([value])
    else:
        raise AssertionError(value)

# CPython stores two separate, immortal 128-entry character arrays.
for value in range(256):
    assert ordinal(value) is chr(value)
for value in (256, 0xD7FF, 0xD800, 0xDFFF, 0xFFFF, 0x10000, 0x10FFFF):
    assert ordinal(value) == chr(value)
for value in (-(2**31), -1, 0x110000, 2**31 - 1):
    try:
        ordinal(value)
    except ValueError as error:
        assert str(error) == "chr() arg not in range(0x110000)"
    else:
        raise AssertionError(value)

for s in ["", "aaa", "🐍ab🐍", "a\0é", "λ_2", "\ud800", "class", "0abc"]:
    assert identifier(s) == s.isidentifier()
    for i, ch in enumerate(s):
        assert read(s, i) == ord(ch)
        assert ordinal(ord(ch)) == ch
    raw = s.encode("utf-8", "surrogatepass")
    assert sized(s, raw, len(raw)) == ("\ud800" not in s)
    assert equal(s, raw) == ("\0" not in s and "\ud800" not in s)
    assert not equal(s, b"\xff")
    for t in ["", "a", "aa", "🐍", "\0", "🐍ab", "λ", s]:
        assert contains(s, t) == (t in s)
        assert compare(s, t) == (s > t) - (s < t)
        assert concat(s, t) == s + t
        for a, b in [(-99, 100), (-3, -1), (0, len(s)), (0, 0), (3, 1), (9, 10),
                     (-sys.maxsize-1, sys.maxsize)]:
            assert count(s, t, a, b) == s.count(t, a, b)
            for d in (-1, 1):
                expected = (s.find if d > 0 else s.rfind)(t, a, b)
                assert find(s, t, a, b, d) == expected
                assert tail(s, t, a, b, d) == (s.endswith if d > 0 else s.startswith)(t, a, b)
                if len(t) == 1:
                    assert find_char(s, ord(t), a, b, d) == expected

assert ascii_cmp("abc", b"abc") == 0
assert ascii_cmp("a\0b", b"ab") == -1
assert ascii_cmp("a\0λ", b"ab") == 1
assert substring("a🐍b", 1, 2) == "🐍"
assert substring("xy", 3, 2) == ""


class Custom(str):
    def __str__(self):
        raise AssertionError("should use storage")


copy = convert(Custom("s"))
assert type(copy) is str and copy == "s"
for error, fn, args in [(IndexError, read, ("xy", -1)), (IndexError, substring, ("xy", 0, -1))]:
    try:
        fn(*args)
    except error:
        pass
    else:
        raise AssertionError(fn)
