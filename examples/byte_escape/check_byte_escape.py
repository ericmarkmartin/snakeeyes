"""Exercise PyBytes_DecodeEscape and warning-to-exception promotion."""
import ctypes as c
import sys
import warnings

lib = c.PyDLL(sys.argv[1])
strict = lib.client_strict
strict.argtypes = [c.c_char_p, c.c_ssize_t]
strict.restype = c.py_object
decoder = lib.client_decode
decoder.argtypes = [c.c_char_p, c.c_ssize_t, c.c_char_p, c.c_ssize_t, c.c_char_p]
decoder.restype = c.py_object


def decode(data, errors=None):
    # The two legacy parameters are unused even with an unknown encoding.
    return decoder(data, len(data), errors, 12345, b"snakeeyes-invalid")


def fails(data, errors, why):
    try:
        decode(data, errors)
    except ValueError as exc:
        assert why in str(exc)
        return
    raise AssertionError((data, errors, why))


for raw, expected in [
    (b"", b""),
    (b"a\x00\xff", b"a\x00\xff"),
    (b"a\\\nb", b"ab"),
    (br"\xF0\x0a\377\12\08", b"\xf0\n\xff\n\0" + b"8"),
    (br"\a\b\f\n\r\t\v", bytes([7, 8, 12, 10, 13, 9, 11])),
    (bytes([92, 92, 92, 39, 92, 34]), bytes([92, 39, 34])),
]:
    assert strict(raw + b"\\", len(raw)) == expected
    assert decode(raw, b"unrecognised") == expected

for mode in [None, b"ignore", b"replace", b"strict", b"unrecognised"]:
    fails(b"abc\\", mode, "Trailing")
for raw, tail in [(br"\x", b""), (br"\xA", b""), (br"\xa~", b"~"), (br"\xGG\n", b"GG\n")]:
    assert decode(raw, b"replace") == b"?" + tail
    assert decode(raw, b"ignore") == tail
    fails(b"abc" + raw, None, "position 3")
    fails(raw, b"strict", "position 0")
    fails(raw, b"unrecognised", "unknown")

with warnings.catch_warnings(record=True) as log:
    warnings.simplefilter("always")
    fails(br"\q\x", None, "position 2")
    assert not log
    assert decode(br"\400\q\777") == b"\0\\q\xff"
    assert len(log) == 1 and log[0].category is DeprecationWarning
    assert "octal" in str(log[0].message) and "400" in str(log[0].message)
    assert decode(br"\q\777\z") == b"\\q\xff\\z"
    assert len(log) == 2 and r"\q" in str(log[1].message)
    warnings.simplefilter("error")
    for raw in [br"\u", br"\400"]:
        try:
            decode(raw)
        except DeprecationWarning:
            continue
        raise AssertionError(raw)
