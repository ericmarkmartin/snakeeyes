"""Check wide transfers with spare capacity, truncation, NULs and lone surrogates."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, size = c.py_object, c.c_void_p, c.c_ssize_t
word, wide = c.c_uint32, c.c_int32
sentinel = 123456789
assert c.sizeof(c.c_wchar) == 4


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


as_ucs = bind("ucs4", obj, c.POINTER(word), size, c.c_int)
copy_ucs = bind("ucs4_copy", obj)
from_wide = bind("from_wide", c.POINTER(wide), size, result=obj)
as_wide = bind("wide", ptr, c.POINTER(wide), size, result=size)
copy_wide = bind("wide_copy", ptr, c.POINTER(size))
first = bind("first", obj, result=word)
release = c.pythonapi.PyMem_Free
release.argtypes = [ptr]
release.restype = None


def check_copy(p, values):
    assert p
    try:
        assert list((word * len(values)).from_address(p)) == values
    finally:
        release(p)


for value in ["", "\0", "a\0b", "abc", "é", "⚙", "🐍", "\ud800\udc00", "\udfff"]:
    n = len(value)
    data = [ord(c) for c in value]
    chars = data + [0]
    arr = (wide * (n + 1))(*chars)
    assert from_wide(arr, n) == value
    assert from_wide(arr, -1) == value.split("\0", 1)[0]
    assert as_wide(id(value), None, -7) == n + 1
    assert first(value) == chars[0]
    check_copy(copy_ucs(value), chars)
    count = size(-1)
    check_copy(copy_wide(id(value), count), chars)
    assert count.value == n
    if "\0" in value:
        fails(ValueError, copy_wide, id(value), None)
    else:
        check_copy(copy_wide(id(value), None), chars)

    blank = [sentinel] * (n + 4)
    for cap in range(n + 4):
        out = (wide * len(blank))(*blank)
        assert as_wide(id(value), out, cap) == min(n, cap)
        prefix = chars[:cap]
        assert list(out) == prefix + blank[len(prefix):]
        for flag in (0, 1, -2):
            out = (word * len(blank))(*blank)
            expected = chars if flag else data
            if cap < len(expected):
                fails(SystemError, as_ucs, value, out, cap, flag)
                expected = [0] if cap and flag else []
            else:
                assert as_ucs(value, out, cap, flag) == c.addressof(out)
            assert list(out) == expected + blank[len(expected):]

assert from_wide(None, 0) == ""
for n in (1, -1):
    fails(SystemError, from_wide, None, n)
for code in (-1, 0x110000):
    fails(ValueError, from_wide, (wide * 1)(code), 1)
fails(SystemError, as_ucs, "ab", None, 2, 0)
out = (word * 2)(1, 2)
fails(SystemError, as_ucs, "ab", out, -1, 1)
assert list(out) == [1, 2]
for p, cls in [(None, SystemError), (id(None), TypeError)]:
    out = (wide * 2)(1, 2)
    fails(cls, as_wide, p, out, 2)
    assert list(out) == [1, 2]
    fails(cls, copy_wide, p, size())
