"""Exercise getargs.c's scalar units on a GIL-enabled LP64 build."""
import ctypes as c
import sys
import warnings

lib = c.PyDLL(sys.argv[1])
assert c.sizeof(c.c_ssize_t) == c.sizeof(c.c_long) == c.sizeof(c.c_longlong) == 8


def bind(name, *types):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [c.py_object, c.c_char_p, *map(c.POINTER, types)]
    fn.restype = c.c_int
    return fn


def run(fn, args, fmt, *outputs, error=None):
    dest = [ty._type_() for ty in fn.argtypes[2:]]
    for cell in dest:
        cell.value = b"!" if type(cell) is c.c_char else 33
    try:
        result = fn(args, fmt, *map(c.byref, dest))
    except Exception as exc:
        if error is None or type(exc) is not error:
            raise
    else:
        assert error is None and result == 1, (args, fmt, result)
    assert tuple(cell.value for cell in dest) == outputs, (fmt, args, dest, outputs)


read = bind("read_scalar")
scalar = bind("scalar", c.c_int)
pair = bind("pair", c.c_int, c.c_ssize_t)
small = bind("small", c.c_ubyte, c.c_short, c.c_ushort)
chars = bind("chars", c.c_char, c.c_int, c.c_int, c.c_int)
words = bind("words", c.c_uint, c.c_long, c.c_ulong, c.c_longlong, c.c_ulonglong)

for value in (-(1 << 31), -1, 0, 1, (1 << 31) - 1):
    # A successful -1 must be distinguished by the exception indicator.
    assert read((value,), b"i:scalar") == value
    run(scalar, (value,), b"i", value)
for value in (-(1 << 31) - 1, 1 << 31, 1 << 64):
    run(scalar, (value,), b"i", 33, error=OverflowError)
for value in (None, [], [0], -1, "", "False"):
    assert read((value,), b"p") == int(bool(value))
for point in ("\x00", "a", "\udfff", "\U0001f40d", "\U0010ffff"):
    assert read((point,), b"C") == ord(point)
for bad in ("", "xy", b"x", bytearray(b"x"), 1):
    run(scalar, (bad,), b"C", 33, error=TypeError)
for i in range(256):
    octet = bytes([i])
    run(chars, (octet, "\0", (), -7), b"cCpi", octet, 0, 0, -7)
    run(chars, (bytearray(octet),), b"c|Cpi", octet, 33, 33, 33)
for bad in (memoryview(b"!"), "x", b"", b"xy"):
    run(chars, (bad,), b"c|Cpi", b"!", 33, 33, 33, error=TypeError)
run(chars, (b"\xff", "xy"), b"cC|pi", b"\xff", 33, 33, 33, error=TypeError)

events = []


class Index:
    def __init__(self, n):
        self.value = n

    def __index__(self):
        events.append(("index", self.value))
        return self.value


class Int(int):
    def __index__(self):
        raise AssertionError("an integer subclass bypasses __index__")


class SetNext:
    def __init__(self, new):
        self.new = new

    def __bool__(self):
        events.append("truth")
        next_value.value = self.new
        return True


next_value = Index(11)
for n in (-(1 << 63), -1, 0, 1, (1 << 63) - 1, -(1 << 63) - 1, 1 << 63):
    events.clear()
    if -(1 << 63) <= n < (1 << 63):
        run(pair, (SetNext(n), next_value), b"pn", 1, n)
    else:
        run(pair, (SetNext(n), next_value), b"pn", 1, 33, error=OverflowError)
    assert events == ["truth", ("index", n)]
events.clear()
run(pair, (SetNext(7),), b"pn", 33, 33, error=TypeError)
assert not events
run(pair, (SetNext(7),), b"p|n", 1, 33)
assert events == ["truth"]


class Raises:
    def __bool__(self):
        raise ValueError("first")

    def __index__(self):
        raise LookupError("second")


events.clear()
run(pair, (Raises(), next_value), b"pn", 33, 33, error=ValueError)
assert not events
run(pair, (0, Raises()), b"pn", 0, 33, error=LookupError)
run(pair, (1, 1.0), b"pn", 1, 33, error=TypeError)

for n in (-2**91, -65537, -32769, -32768, -1, 0, 255, 256, 32767, 32768, 2**96):
    if 0 <= n < 256:
        run(small, (Index(n),), b"b|hH", n, 33, 33)
    else:
        run(small, (Index(n),), b"b|hH", 33, 33, 33, error=OverflowError)
    if -32768 <= n < 32768:
        run(small, (-1, Index(n)), b"Bh|H", 255, n, 33)
    else:
        run(small, (-1, Index(n)), b"Bh|H", 255, 33, 33, error=OverflowError)
    run(small, (Index(n), Int(-1), Index(n)), b"BhH", n % 256, -1, n % 65536)
    run(words, (Index(n), Index(17), Int(n), Index(-8), Int(n)), b"IlkLK",
        n % (2**32), 17, n % (2**64), -8, n % (2**64))

# In the pinned 3.13 runtime k and K insist on a real integer.
events.clear()
run(words, (0, 1, Index(7)), b"Ilk|LK", 0, 1, 33, 33, 33, error=TypeError)
run(words, (0, 1, 2, 3, Index(7)), b"IlkLK", 0, 1, 2, 3, 33, error=TypeError)
assert not events
for n in (-(1 << 63), (1 << 63) - 1):
    run(words, (0, Index(n), 2, Index(n)), b"IlkL|K", 0, n, 2, n, 33)
for n in (-(1 << 63) - 1, 1 << 63):
    run(words, (0, Index(n)), b"Il|kLK", 0, 33, 33, 33, 33, error=OverflowError)
    run(words, (0, 1, 2, Index(n)), b"IlkL|K", 0, 1, 2, 33, 33, error=OverflowError)

with warnings.catch_warnings():
    warnings.simplefilter("error", DeprecationWarning)
    run(pair, (1, Index(Int(9))), b"pn", 1, 33, error=DeprecationWarning)
    run(pair, (1, Int(9)), b"pn", 1, 9)
