"""Use the exact promoted C types consumed by the pinned do_mkvalue."""
import ctypes as c
import sys


lib = c.PyDLL(sys.argv[1])


def builder(fn, ty):
    fn.argtypes = (c.c_char_p, ty)
    fn.restype = c.py_object
    return fn


cases = [
    (lib.client_build_int, c.c_int, b"bBhi", True),
    (lib.client_build_uint, c.c_uint, b"HI", False),
    (lib.client_build_long, c.c_long, b"nl", True),
    (lib.client_build_ulong, c.c_ulong, b"k", False),
    (lib.client_build_long_long, c.c_longlong, b"L", True),
    (lib.client_build_ulong_long, c.c_ulonglong, b"K", False),
]

for function, ctype, units, signed in cases:
    convert = builder(function, ctype)
    top = 1 << (8 * c.sizeof(ctype) - int(signed))
    for code in units:
        for value in (0, 1, 255, 256, 65536, top - 1, -top if signed else 0):
            result = convert(bytes([code]), value)
            assert type(result) is int and result == value

integer = builder(lib.client_build_int, c.c_int)
for number in (0, 1, -1, 128, 255, 256, -513, 2**31 - 1):
    result = integer(b"c", number)
    assert type(result) is bytes and result == bytes([number % 256])

for number in (0, ord("λ"), 0xD800, 0x1F40D, 0x10FFFF):
    result = integer(b"C", number)
    assert type(result) is str and result == chr(number)

for number in (-1, 0x110000, 2**31 - 1):
    try:
        integer(b"C", number)
    except ValueError:
        pass
    else:
        raise AssertionError(number)

roundtrip = lib.client_roundtrip
roundtrip.argtypes = c.c_char_p, c.c_int
roundtrip.restype = c.c_int
for unit in (b"b", b"B", b"h", b"i"):
    for number in (-2**31, -1, 0, 1, 1234567, 2**31 - 1):
        assert roundtrip(unit, number) == number
