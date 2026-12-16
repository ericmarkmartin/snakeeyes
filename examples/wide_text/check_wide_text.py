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


# Exercise one and two complete four-unit groups, then each possible
# scalar remainder. Include embedded zeroes in every representation.
values = ["", "\0", "a\0b", "abc", "é", "⚙", "🐍", "\ud800\udc00", "\udfff",
          "é⚙🐍\ud800" * 11, "é⚙🐍\ud800" * 11 + "\0", "\U0010ffff"]
for lead in ("A", "é", "⚙", "\ud800", "🐍"):
    for n in range(4, 12):
        values.append((lead + "\0xy") * (n // 4) + (lead + "ab")[: n % 4])

for value in values:
    n = len(value)
    data = [ord(c) for c in value]
    chars = data + [0]
    arr = (wide * (n + 1))(*chars)
    assert from_wide(arr, n) == value
    assert from_wide(arr, -1) == value.split("\0", 1)[0]
    for capacity in (-sys.maxsize - 1, -7, n, sys.maxsize):
        assert as_wide(id(value), None, capacity) == n + 1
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
# Every single Latin-1 unit goes through the cache. A zero is data for
# an explicit one-unit input and ends a sentinel-terminated input.
for code in range(256):
    src = (wide * 2)(code, 0)
    assert from_wide(src, 1) is chr(code)
    assert from_wide(src, -1) == (chr(code) if code else "")
    assert list(src) == [code, 0]

# Counted inputs have no terminator to borrow. Exercise every storage
# boundary and copy back from the newly allocated object itself.
for peak in (0, 1, 0x7f, 0x80, 0xff, 0x100, 0xd7ff, 0xd800, 0xdfff,
             0xe000, 0xffff, 0x10000, 0x10ffff):
    for n in range(1, 13):
        raw = [0] * (n - 1) + [peak]
        src = (wide * n)(*raw)
        value = from_wide(src, n)
        assert [ord(c) for c in value] == raw
        cap = as_wide(id(value), None, -1)
        assert cap == n + 1
        out = (wide * cap)(*([sentinel] * cap))
        assert as_wide(id(value), out, cap) == n
        assert list(out) == raw + [0] and list(src) == raw

for code in (-2**31, -65535, -1, 0x110000, 2**31 - 1):
    message = f"character U+{code & 0xffffffff:x} is not in range [U+0000; U+10ffff]"
    for prefix in ([], [0x10ffff], [65, 0xd800, 0x10000, 0xdfff]):
        raw = prefix + [code, 0x110001, 0]
        src = (wide * len(raw))(*raw)
        for count in (len(prefix) + 1, len(raw), -1):
            try:
                from_wide(src, count)
            except ValueError as exc:
                assert str(exc) == message, (str(exc), message)
            else:
                raise AssertionError((raw, count))
            assert list(src) == raw
    stopped = (wide * 3)(65, 0, code)
    assert from_wide(stopped, -1) == "A"
    fails(ValueError, from_wide, stopped, 3)
fails(SystemError, as_ucs, "ab", None, 2, 0)
out = (word * 2)(1, 2)
fails(SystemError, as_ucs, "ab", out, -1, 1)
assert list(out) == [1, 2]
for p, cls in [(None, SystemError), (id(None), TypeError)]:
    out = (wide * 2)(1, 2)
    fails(cls, as_wide, p, out, 2)
    assert list(out) == [1, 2]
    count = size(sentinel)
    fails(cls, copy_wide, p, count)
    assert count.value == sentinel
    fails(cls, copy_wide, p, None)
