"""Observe decoded prefixes and both optional output arguments."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
size, integer, text = c.c_ssize_t, c.c_int, c.c_char_p
order_ptr = c.POINTER(integer)
count_ptr = c.POINTER(size)


def bind(name, *extra):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [text, size, text, *extra]
    fn.restype = c.py_object
    return fn


utf7 = bind("utf7", count_ptr)
utf8 = bind("utf8", count_ptr)
utf16 = bind("utf16", order_ptr, count_ptr)
utf32 = bind("utf32", order_ptr, count_ptr)
final16 = bind("final16", order_ptr)
final32 = bind("final32", order_ptr)


def fails(fn, data, *slots):
    try:
        fn(data, len(data), None, *slots)
    except UnicodeDecodeError:
        return
    raise AssertionError((fn, data))


for fn, data, expected, consumed in [
    (utf8, b"", "", 0),
    (utf8, b"A\xf0\x9f", "A", 1),
    (utf8, b"\0\xc2", "\0", 1),
    (utf8, b"\xed\xa0", "", 0),
    (utf8, "🐍".encode(), "🐍", 4),
    (utf7, b"A+", "A", 1),
    (utf7, b"A+AO0", "A", 1),
    (utf7, b"A+AO0-", "Aí", 6),
    (utf7, b"A+-B", "A+B", 4),
    (utf7, "🐍".encode("utf-7"), "🐍", 8),
]:
    count = size(-17)
    assert fn(data, len(data), None, c.byref(count)) == expected
    assert count.value == consumed

assert utf7(b"A+AO0", 5, None, None) == "Aí"
assert utf8(b"x\xff", 2, b"replace", None) == "x\ufffd"
for fn, data in [
    (utf7, b"+!"), (utf7, b"+A-"), (utf7, b"\x80"),
    (utf8, b"\xff"), (utf8, b"\xc0"), (utf8, b"\xed\xa0\x80"), (utf8, b"\xf4\x90"),
]:
    count = size(-17)
    fails(fn, data, c.byref(count))
    assert count.value == -17
fails(utf8, b"abc\xe2", None)

for fn, final, data, initial, resulting, expected, consumed in [
    (utf16, final16, b"", 0, 0, "", 0),
    (utf16, final16, b"\xff", 0, 0, "", 0),
    (utf16, final16, b"\xff\xfe", 0, -1, "", 2),
    (utf16, final16, b"\xfe\xff", 1, 1, "\ufeff", 2),
    (utf16, final16, b"A\0B", 0, 0, "A", 2),
    (utf16, final16, b"\xfe\xff\xd8\x3d\xdc", 0, 1, "", 2),
    (utf16, final16, b"\xfe\xff\xd8\x3d\xdc\x0d", 0, 1, "🐍", 6),
    (utf32, final32, b"\xff\xfe\0\0", -1, -1, "\ufeff", 4),
    (utf32, final32, b"\0\0\xfe\xff\0\0\0A\0", 0, 1, "A", 8),
    (utf32, final32, b"\xff\xfe\0\0\x0d\xf4\x01\0", 0, -1, "🐍", 8),
]:
    order, count = integer(initial), size(-17)
    assert fn(data, len(data), None, c.byref(order), c.byref(count)) == expected
    assert (order.value, count.value) == (resulting, consumed)
    for decode, args in [(fn, (None,)), (final, ())]:
        order.value = initial
        if consumed == len(data):
            assert decode(data, len(data), None, c.byref(order), *args) == expected
        else:
            fails(decode, data, c.byref(order), *args)
        assert order.value == resulting

assert final16(b"\xfe\xff\x00a", 4, None, None) == "a"
assert final32(b"A\0\0\0", 4, None, None) == "A"
for fn, data, resulting in [
    (utf16, b"\xfe\xff\xdc\x00", 1),
    (utf16, b"\xff\xfe\x00\xd8\x00\x00", -1),
    (utf32, b"\0\0\xfe\xff\0\x11\0\0", 1),
]:
    order, count = integer(0), size(-17)
    fails(fn, data, c.byref(order), c.byref(count))
    assert (order.value, count.value) == (resulting, -17)


def recover(exc):
    assert exc.object == b"\xff"
    exc.object = b"ABCD"
    return ("?", 1)


# The callback changes the input against which CPython measures consumed.
codecs.register_error("snakeeyes_recover", recover)
count = size(-17)
assert utf8(b"\xff", 1, b"snakeeyes_recover", c.byref(count)) == "?BCD"
assert count.value == 4
