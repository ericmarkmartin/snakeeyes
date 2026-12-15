"""Explicit lengths preserve interior zeroes. Negative lengths rescan."""
import ctypes as c
import sys


def bind(fn, kind, *extra):
    fn.restype = c.py_object
    fn.argtypes = c.c_char_p, kind, *extra
    return fn


def raises(exc, fn, *args):
    try:
        fn(*args)
    except exc as error:
        return error
    raise AssertionError(exc)


lib = c.PyDLL(sys.argv[1])
plain = bind(lib.client_string, c.c_char_p)
sized = bind(lib.client_counted, c.c_char_p, c.c_ssize_t)
wide = bind(lib.client_wide, c.c_wchar_p)
wsized = bind(lib.client_counted_wide, c.c_wchar_p, c.c_ssize_t)

sample = "a🐍\0λ"
raw = sample.encode()
for spec in (b"s", b"z", b"U", b"y"):
    counted = spec + b"#"
    expected = raw if spec == b"y" else sample
    short = expected.split(b"\0" if spec == b"y" else "\0")[0]
    assert plain(spec, None) is None
    assert plain(spec, raw) == short
    for n in (-2**63, -21, -1, 0, 2**63 - 1):
        assert sized(counted, None, n) is None
    for n in (-2**63, -21, -1):
        assert sized(counted, raw, n) == short
    assert sized(counted, raw, 0) == expected[:0]
    assert sized(counted, raw, len(raw)) == expected
    if spec == b"y":
        assert sized(counted, b"\xff\x80\0", 3) == b"\xff\x80\0"
    else:
        raises(UnicodeDecodeError, sized, counted, raw, 3)
        raises(UnicodeDecodeError, plain, spec, b"\xff")

assert c.sizeof(c.c_wchar) == 4
assert wide(b"u", None) is None
assert wide(b"u", sample) == "a🐍"
chars = c.create_unicode_buffer(sample)
assert wsized(b"u#", chars, len(sample)) == sample
assert wsized(b"u#", chars, -7) == "a🐍"
assert wsized(b"u#", chars, 0) == ""
assert wsized(b"u#", None, 1234) is None
assert wsized(b"u#", "\ud800", 1) == "\ud800"
bad = (c.c_int * 1)(0x110000)
raises(ValueError, wsized, b"u#", c.cast(bad, c.c_wchar_p), 1)
