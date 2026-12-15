"""Opaque-double parsing, end pointers, formatting, tags and release."""

import ctypes as c
import math
import random
import struct
import sys

lib = c.PyDLL(sys.argv[1])
parse = lib.inspect_parse
parse.argtypes = [c.c_char_p, c.c_int, c.py_object, c.POINTER(c.c_double), c.POINTER(c.c_ssize_t)]
parse.restype = c.py_object
delimiter = lib.inspect_delimiter
delimiter.argtypes = [c.c_char_p, c.POINTER(c.c_ubyte)]
delimiter.restype = c.py_object
render = lib.inspect_format
render.argtypes = [c.py_object, c.c_char, c.c_int, c.c_int, c.POINTER(c.c_int)]
render.restype = c.py_object
classify = lib.client_classify
classify.argtypes = [c.py_object, c.POINTER(c.c_int)]
classify.restype = None


def check(raw, expected, pos=None, overflow=None, error=None):
    value, cursor, byte = c.c_double(), c.c_ssize_t(), c.c_ubyte()
    exc = parse(raw, pos is not None, overflow, value, cursor)
    assert (None if exc is None else type(exc)) is error, (raw, exc)
    if math.isnan(expected):
        assert math.isnan(value.value)
    else:
        assert value.value == expected
    assert math.copysign(1, value.value) == math.copysign(1, expected)
    assert cursor.value == (-1 if pos is None else pos)
    if pos is not None and overflow is None:
        exc = delimiter(raw, byte)
        assert (None if exc is None else type(exc)) is error
        assert byte.value == (raw + b"\x00")[pos]


check(b"-1", -1.0)
check(b"-1", -1.0, 2)
check(b"+.25E-2!", 0.0025, 7)
check(b"-1.e+", -1.0, 3)
check(b"+123.", 123.0, 5)
check(b"-0.0", -0.0, 4)
check(b"0x1p+3", 0.0, 1)
check(b"1_000", 1.0, 1)
check(b"2  ", 2.0, 1)
check(b"42\x00tail", 42.0, 2)
check(b"8\xff", 8.0, 1)
check(b"-INFiniTy!", -math.inf, 9)
check(b"iNfinite", math.inf, 3)
check(b"+nAn(1)", math.nan, 4)
check(b"-NaN", -math.nan, 4)
check(b"-1e999", -math.inf, 6)
check(b"-1e-999", -0.0, 7, OverflowError)
check(b"INF", math.inf, 3, OverflowError)
for raw in b" 2", b"", b".", b" -1", b"e1", b"-.e2", b"--3", b"iN", b"+", b"_1":
    check(raw, -1.0, 0, error=ValueError)
for raw in b"2 ", b"-0_", b"infinite", b"nan(payload)", b"1_000", b"1e-", b"":
    check(raw, -1.0, error=ValueError)


class TooLarge(OverflowError):
    pass


class Broken(OverflowError):
    def __init__(self, message):
        raise LookupError(message)


check(b"1e999x", -1.0, 5, TooLarge, TooLarge)
check(b"1e999x", -1.0, overflow=TooLarge, error=ValueError)
check(b"1e999", -1.0, 5, Broken, LookupError)

cases = [
    (0.25, b"f", 4, 1, b"+0.2500"),
    (-0.002, b"f", 2, 8, b"0.00"),
    (-0.0, b"r", 0, 11, b"+0.0"),
    (12.0, b"r", 0, 0, b"12"),
    (120.0, b"r", 0, 2, b"120.0"),
    (7.0, b"E", 2, 1, b"+7.00E+00"),
    (-1.2e308, b"r", 0, 0, b"-1.2e+308"),
    (2.5, b"g", 0, 0, b"2"),
    (100.0, b"G", 3, 2, b"1E+02"),
    (2.0, b"g", 4, 4, b"2.000"),
    (42.0, b"F", 0, 4, b"42."),
    (math.inf, b"e", 3, 1, b"+inf"),
    (-math.inf, b"F", 2, 3, b"-INF"),
    (-math.nan, b"G", 5, 1, b"+NAN"),
    (-math.nan, b"r", 0, 0, b"nan"),
]
for value, code, precision, flags, expected in cases:
    tag = c.c_int(-1)
    assert render(value, code, precision, flags, tag) == expected
    assert tag.value == (2 if math.isnan(value) else 1 if math.isinf(value) else 0)
    assert render(value, code, precision, flags, None) == expected
    second = c.c_int(-1)
    classify(value, second)
    assert second.value == tag.value
    classify(value, None)

for code, n in (b"R", 0), (b"r", 1), (b"?", 2):
    tag = c.c_int(123)
    try:
        render(1.0, code, n, 0, tag)
    except SystemError:
        assert tag.value == 123
    else:
        raise AssertionError((code, n))

rng = random.Random(2026)
for _ in range(300):
    value, = struct.unpack("!d", rng.randbytes(8))
    if math.isfinite(value):
        raw = render(value, b"r", 0, 2, None)
        assert raw == repr(value).encode("ascii")
        check(raw, value, len(raw))
