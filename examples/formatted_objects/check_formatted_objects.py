"""One string argument, precision and the two va_list consumption policies."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
unicode = lib.client_unicode
binary = lib.client_bytes
check = lib.client_check
vlist = lib.inspect_list
unicode.argtypes = binary.argtypes = check.argtypes = (c.c_char_p, c.c_char_p)
vlist.argtypes = (c.c_int, c.c_char_p, c.c_char_p)
unicode.restype = binary.restype = vlist.restype = c.py_object
check.restype = c.c_void_p

for arg in [b"", b"A", b"a\0b", b"%s", "🌊🐍".encode(), b"\xed\xa0", b"a\xff", b"z" * 4096]:
    visible = arg.split(b"\0")[0]
    for precision in [None, 0, 1, 3, 5, 65, 2147483647]:
        spec = b"%s" if precision is None else b"%.00" + str(precision).encode() + b"s"
        fmt = b"%%[" + spec + b"]%%"
        # The CPython bytes formatter treats precision zero as unspecified.
        expected_bytes = b"%[" + (visible[:precision] if precision else visible) + b"]%"
        expected_text = "%[" + visible[:precision].decode("utf8", "replace") + "]%"
        assert binary(fmt, arg) == vlist(1, fmt, arg) == expected_bytes
        assert unicode(fmt, arg) == expected_text
        assert vlist(0, fmt, arg) == (expected_text, expected_text)
        assert check(fmt, arg) is None
