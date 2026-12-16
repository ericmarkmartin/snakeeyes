"""Check typed PyUnicode_FromFormat[V] calls on CPython with the GIL."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])


def wrapper(name, *args):
    fn = getattr(lib, name)
    fn.argtypes = (c.c_char_p, *args)
    fn.restype = c.py_object
    return fn


literal = wrapper("client_literal")
one = wrapper("client_one", c.py_object)
pair = wrapper("client_pair", c.py_object, c.py_object)
width = wrapper("client_width", c.c_int, c.c_int, c.py_object)
narrow = wrapper("client_narrow", c.c_int, c.c_int, c.c_char_p)
wide = wrapper("client_wide", c.c_int, c.c_int, c.c_wchar_p)
fallback = wrapper("client_fallback", c.c_void_p, c.c_char_p)
wide_fallback = wrapper("client_wide_fallback", c.c_void_p, c.c_wchar_p)
numbers = wrapper("client_numbers", c.c_ssize_t, c.c_size_t, c.c_uint, c.c_int)
wide_numbers = wrapper("client_wide_numbers", c.c_longlong, c.c_ulonglong)
character = wrapper("client_character", c.c_int)
address = wrapper("client_address", c.c_void_p)
mixed = wrapper("client_mixed", c.py_object, c.c_char_p, c.py_object, c.c_ssize_t)
repeat = wrapper("inspect_repeat", c.py_object, c.py_object)


def expect(error, fn, *args):
    try:
        fn(*args)
    except error as exc:
        return exc
    raise AssertionError(f"expected {error.__name__}")


assert literal(b"") == ""
assert literal(b"[%%]%%%%") == "[%]%%"
assert numbers(b"%zd=%zu/%X/%i", -(2**63), 2**64 - 1, 2**32 - 1, -(2**31)) == (
    "-9223372036854775808=18446744073709551615/FFFFFFFF/-2147483648"
)
assert numbers(b"%06.3zd %-8.5zu %#x %c", -17, 9, 254, 0x1F40D) == "-00017 00009    fe 🐍"
assert numbers(b"%ld %lu %o %.0d", -2, 77, 0o755, 0) == "-2 77 755 0"
assert numbers(b"%td %ju %#o %d", -2, 77, 0o755, 13) == "-2 77 755 13"
assert wide_numbers(b"%-05.3lld/%llX", -17, 2**64 - 1) == "-017 /FFFFFFFFFFFFFFFF"
assert wide_numbers(b"%lld/%llo", -(2**63), 2**64 - 1) == f"{-(2**63)}/{2**64 - 1:o}"
assert character(b"%c", 0) == "\0"
assert character(b"%c", 0x10FFFF) == chr(0x10FFFF)
assert character(b"%c", 0xD800) == "\ud800"
for n in [-1, 0x110000]:
    expect(OverflowError, character, b"%c", n)
ptr = c.c_long(42)
assert address(b"%p", c.byref(ptr)) == hex(c.addressof(ptr))

# Precision counts input bytes, wchar_t units or Python code points.
for n in range(12):
    text = "é🐍tail"
    for size in [-8, 0, 3, 8]:
        align = str.ljust if size < 0 else str.rjust
        assert width(b"%*.*U", size, n, text) == align(text[:n], abs(size))
        assert wide(b"%*.*ls", size, n, text) == align(text[:n], abs(size))
        clipped = text.encode()[:n].decode("utf-8", "replace")
        assert narrow(b"%*.*s", size, n, text.encode()) == align(clipped, abs(size))
assert narrow(b"%*.*s", 0, 4, b"\xff\xe0\xa0Z") == "\ufffd\ufffdZ"
assert narrow(b"%*.*s", 0, 9, b"a\0b") == "a"
value = "a\0b🐍"
assert one(b"%U", value) == value
assert fallback(b"%V", id(value), None) == value
assert fallback(b"%.2V", id(value), b"ignored") == "a\0"
assert fallback(b"%.2V", None, "🐍".encode()) == "\ufffd"
assert wide_fallback(b"%lV", id(value), None) == value
assert wide_fallback(b"%.1lV", None, "🐍!") == "🐍"


class Sample:
    __module__ = "snakeeyes"

    def __str__(self):
        return "string"

    def __repr__(self):
        return "répr"


item = Sample()
assert one(b"%T", item) == "snakeeyes.Sample"
assert one(b"%#T", item) == "snakeeyes:Sample"
assert one(b"%#N", Sample) == "snakeeyes:Sample"
assert one(b"%N", str) == "str"
expect(TypeError, one, b"%N", item)
assert one(b"%A", item) == "r\\xe9pr"
assert pair(b"%-6.2R/%S", item, item) == "ré    /string"
assert mixed(b"%S{%s} %R %zd", item, b"a\xff", item, -23) == "string{a�} répr -23"

events = []
fault = LookupError("first rendering failed")


class Temp(str):
    def __del__(self):
        events.append("release")


class Mutable:
    first = True

    def __repr__(self):
        events.append("repr")
        if self.first:
            self.first = False
            raise fault
        return Temp("R")

    def __str__(self):
        events.append("str")
        return "S"


x = Mutable()
first, second = repeat(b"%R:%S", x, x)
assert first is fault and second == "R:S"
assert events == ["repr", "repr", "release", "str"]
events.clear()
x.first = True
assert expect(LookupError, pair, b"%R:%S", x, x) is fault
assert events == ["repr"]


class Invalid:
    def __repr__(self):
        return 17


expect(TypeError, pair, b"%R%S", Invalid(), x)
assert events == ["repr"]

# Exercise rejected syntax as a native boundary case.
expect(ValueError, literal, b"\xff")
expect(ValueError, one, b"%9223372036854775808S", x)
expect(SystemError, character, b"%1c", 65)
expect(SystemError, literal, b"%")

# The generated retry body clears precisely the first failure. The
# second call observes prior mutation but starts at the same cursor.
retry = wrapper("inspect_retry", c.py_object, c.py_object)
events.clear()
x.first = True
assert retry(b"%R:%S", x, x) == "R:S"
assert events == ["repr", "repr", "release", "str"]
events.clear()
assert retry(b"%R:%S", x, x) == "R:S"
assert events == ["repr", "release", "str"]


class AlwaysRaises:
    def __repr__(self):
        events.append("raise")
        raise ValueError(len(events))


events.clear()
error = expect(ValueError, retry, b"%R:%S", AlwaysRaises(), x)
assert error.args == (2,) and events == ["raise", "raise"]
assert error.__context__ is None
