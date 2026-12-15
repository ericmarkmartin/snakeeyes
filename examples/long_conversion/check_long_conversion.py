"""Check the LP64 pointer casts and the end-pointer behavior on CPython 3.13."""

import ctypes as c
import sys
import types


lib = c.PyDLL(sys.argv[1])


def bind(name, result, *args):
    f = getattr(lib, "client_" + name)
    f.argtypes = args
    f.restype = result
    return f


info = bind("info", c.py_object)
parse = bind("parse", c.py_object, c.c_char_p, c.POINTER(c.c_void_p), c.c_int)
decimal = bind("decimal", c.py_object, c.c_char_p)
from_address = bind("from_pointer", c.py_object, c.c_void_p)
as_address = bind("as_pointer", c.c_void_p, c.py_object)
roundtrip = bind("roundtrip", c.c_void_p, c.c_void_p)


def check(raw, base, expected, pos=None):
    buf = c.create_string_buffer(raw)
    end = c.c_void_p(1)
    try:
        value = parse(buf, c.byref(end), base)
    except Exception as exc:
        value = type(exc)
    assert value == expected, (raw, base, value, expected)
    expected_end = 1 if pos is None else c.addressof(buf) + pos
    assert end.value == expected_end, (raw, base, end.value, expected_end)


assert info() == sys.int_info
assert decimal(b" -10_000 ") == -10_000
check(b" \t-0x_A_f  ", 0, -175, 11)
check(b"0B_01", 2, 1, 5)
check(b"0_0", 0, 0, 3)
check(b"010", 10, 10, 3)
check(b"zZ", 36, 1295, 2)
check(b"12\0invalid", 10, 12, 2)
check(b"10", 1, ValueError)
check(b"10", 37, ValueError)
check(b"10", -1, ValueError)
check(b"+_1", 10, ValueError, 1)
check(b"1__2", 10, ValueError, 1)
check(b"  - 2", 10, ValueError, 3)
check(b"0x_", 0, ValueError, 3)
check(b" 1 X", 10, ValueError, 3)
check(b"010", 0, ValueError, 3)
check(b"1\xff", 10, UnicodeDecodeError, 1)

limit = sys.get_int_max_str_digits()
saved = sys.modules.get("_pylong")
try:
    sys.set_int_max_str_digits(640)
    check(b"9" * 641, 10, ValueError)
    check(b"1" * 700, 2, 2**700 - 1, 700)

    # The pinned build delegates very large decimal conversions to Python.
    sys.set_int_max_str_digits(0)
    observed = []

    def convert(text):
        observed.append(text)
        return 123

    sys.modules["_pylong"] = types.SimpleNamespace(int_from_string=convert)
    digits = b"1_" + b"1" * 6000
    check(b" +" + digits + b" ", 10, 123, len(digits) + 3)
    assert observed == [digits.decode()]
    sys.modules["_pylong"].int_from_string = lambda text: object()
    check(digits, 10, TypeError)
finally:
    sys.set_int_max_str_digits(limit)
    if saved is None:
        sys.modules.pop("_pylong", None)
    else:
        sys.modules["_pylong"] = saved


class OnlyIndex:
    def __index__(self):
        raise AssertionError("unexpected conversion callback")


assert from_address(None) == 0
assert roundtrip(None) is None
assert as_address(0) is None
assert as_address(-1) == as_address(2**64 - 1) == 2**64 - 1
assert as_address(-(2**63)) == 2**63
for value, exc in ((2**64, OverflowError), (-(2**63) - 1, OverflowError), (OnlyIndex(), TypeError)):
    try:
        as_address(value)
    except exc:
        pass
    else:
        raise AssertionError(value)

buf = c.create_string_buffer(b"snakeeyes")
for i in range(c.sizeof(buf) + 1):
    p = c.addressof(buf) + i
    assert from_address(p) == p
    assert as_address(from_address(p)) == roundtrip(p) == p
assert c.string_at(roundtrip(c.addressof(buf) + 5)) == b"eyes"
