"""Construct private rows and observe each write through the Limited API client."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
size, char, buf, integer = c.c_ssize_t, c.c_uint32, c.c_char_p, c.c_int
# Allocation belongs to this CPython test fixture. Only the client's
# calls to WriteChar and EqualToUTF8AndSize must use the Limited API.
new = c.pythonapi.PyUnicode_New
new.argtypes, new.restype = [size, char], c.c_void_p
write_char = c.pythonapi.PyUnicode_WriteChar
write_char.argtypes, write_char.restype = [c.c_void_p, size, char], integer
drop = c.pythonapi.Py_DecRef
drop.argtypes, drop.restype = [c.c_void_p], None
raw_sized = c.pythonapi.PyUnicode_EqualToUTF8AndSize
raw_sized.argtypes, raw_sized.restype = [c.c_void_p, buf, size], integer

# Compare immediately after a successful private write. Cover the
# last non-ASCII character disappearing and a scalar scan that
# must read the newly stored character at a nonzero index.
write_equal = lib["client_write_equal"]
write_equal.argtypes = [c.c_void_p, size, char, buf, size]
write_equal.restype = integer
for marker in ("ÿ", "λ", "🐍"):
    private = new(2, ord(marker))
    try:
        # Complete the object inside the client. Keep the reference
        # private using the raw pointer until the last mutation.
        assert write_char(private, 1, 98) == 0
        initial = (marker + "b").encode()
        assert write_equal(private, 0, ord(marker), initial, len(initial)) == 1
        assert write_equal(private, 0, 97, b"ab", 2) == 0
        assert write_equal(private, 0, ord(marker), b"ab", 2) == 0
        for changed in ("\0", "x", marker):
            raw = (marker + changed).encode()
            assert write_equal(private, 1, ord(changed), raw, len(raw)) == 1
            assert write_equal(private, 1, ord(changed), raw + b"x", len(raw) + 1) == 0
        for index, ch, expected in ((-1, 97, IndexError), (2, 97, IndexError),
                                    (-1, 0x110000, IndexError), (0, 0x110000, ValueError)):
            try:
                write_equal(private, index, ch, None, 0)
            except expected:
                pass
            else:
                raise AssertionError((index, ch))
        assert raw_sized(private, raw, len(raw)) == 1
    finally:
        drop(private)
