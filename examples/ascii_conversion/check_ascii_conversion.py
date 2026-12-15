"""Check the LP64 PyOS scanner's value, errno and exact end pointer."""
import ctypes as c
import errno
import sys

lib = c.PyDLL(sys.argv[1], use_errno=True)
string = c.c_char_p


def bind(name, result, *args):
    fn = getattr(lib, "client_" + name)
    fn.restype = result
    fn.argtypes = args
    return fn


compare = bind("compare", c.c_int, string, string)
bounded = bind("bounded", c.c_int, string, string, c.c_ssize_t)
signed = bind("signed", c.c_long, string, c.POINTER(c.c_void_p), c.c_int)
unsigned = bind("unsigned", c.c_ulong, string, c.POINTER(c.c_void_p), c.c_int)
delimiter = bind("delimiter", c.c_ubyte, string)

assert compare(b"AbC", b"aBc") == 0
assert compare(b"A\0tail", b"a") == 0
assert compare(b"AbC", b"a") == ord("b")
assert compare(b"", b"Z") == -ord("z")
assert compare(b"\xff", b"A") == 255 - ord("a")
assert bounded(None, None, 0) == 0
for n in range(4):
    assert bounded(b"aBC\xff", b"Abc!", n) == 0
assert bounded(b"aBC\xff", b"Abc!", 4) == 255 - ord("!")
assert bounded(c.create_string_buffer(b"Ab", 2), c.create_string_buffer(b"aB", 2), 2) == 0


def check(fn, raw, base, number, pos, overflow=False):
    buf = c.create_string_buffer(raw)
    end = c.c_void_p()
    c.set_errno(errno.EDOM)
    assert fn(buf, c.byref(end), base) == number
    assert c.get_errno() == (errno.ERANGE if overflow else errno.EDOM)
    assert end.value == c.addressof(buf) + pos
    c.set_errno(0)
    assert fn(buf, None, base) == number
    assert c.get_errno() == (errno.ERANGE if overflow else 0)
    if fn is signed and base == 10:
        c.set_errno(0)
        assert delimiter(buf) == (raw + b"\0")[pos]
        assert c.get_errno() == (errno.ERANGE if overflow else 0)


for scanner in (signed, unsigned):
    for raw, base, number, pos in [
        (b"", 10, 0, 0),
        (b" \r\t", 10, 0, 3),
        (b"0o70", 0, 56, 4),
        (b"0B11", 2, 3, 4),
        (b"0xfF", 16, 255, 4),
        (b"0", 0, 0, 1),
        (b"0b2", 0, 0, 1),
        (b"0X", 16, 0, 1),
        (b"00  12", 0, 0, 4),
        (b"0012", 0, 0, 2),
        (b"0012", 10, 12, 4),
        (b"0b21", 16, 0xb21, 4),
        (b"9_2", 10, 9, 1),
        (b"9\0tail", 10, 9, 1),
        (b"zZ!", 36, 1295, 2),
        (b"12\xff", 10, 12, 2),
    ]:
        check(scanner, raw, base, number, pos)

check(signed, b" - 0B11", 0, -3, 7)
check(signed, b" +12", 10, 12, 4)
check(signed, b"-", 10, 0, 1)
check(unsigned, b" \t-30", 10, 0, 2)
check(unsigned, b"+30", 10, 0, 0)

assert c.sizeof(c.c_long) == 8
half = 2**63
for number in [-half - 1, -half, half - 1, half, half * 2 - 1, half * 2, 10**150]:
    raw = str(number).encode("ascii")
    fits = -half <= number < half
    check(signed, raw + b":", 10, number if fits else half - 1, len(raw), not fits)
    if number > 0:
        check(unsigned, raw + b":", 10, min(number, half * 2 - 1), len(raw), number >= half * 2)
