"""Compare direct and va_list clients, checking both NUL writes and guards."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
print_one = lib.client_print
print_list = lib.inspect_vprint
print_one.argtypes = print_list.argtypes = (c.c_void_p, c.c_size_t, c.c_char_p, c.c_char_p)
terminated = lib.client_terminated
terminated.argtypes = (c.c_void_p, c.c_char_p, c.c_char_p)
terminated.restype = c.c_ubyte

patterns = (b"%s", b"[%s]", b"%%%.0s%%", b"%.2s", b"%% %.003s %%", b"%.2147483647s")
values = (b"", b"A", b"B" * 7, b"C" * 128, "🐍é".encode(), b"\xff\xfe", b"%%s", b"AB\0tail")
for pattern in patterns:
    for value in values:
        expected = pattern % value.split(b"\0")[0]
        for count in sorted({1, 2, 3, 8, 20, max(1, len(expected)), len(expected) + 1, len(expected) + 2}):
            prefix = expected[:count - 1] + b"\0"
            for fn in (print_one, print_list, terminated):
                if fn == terminated and count != 8:
                    continue
                data = c.create_string_buffer(b"!" * (count + 2), count + 2)
                dst = c.byref(data, 1)
                if fn == terminated:
                    assert fn(dst, pattern, value) == 0
                else:
                    assert fn(dst, count, pattern, value) == len(expected)
                assert data.raw[:1] == data.raw[-1:] == b"!"
                assert data.raw[1:-1].startswith(prefix)
                assert data.raw[-2:-1] == b"\0"

# The required length returned on truncation suffices for one retry.
for fn in (print_one, print_list):
    first = c.create_string_buffer(3)
    size = fn(first, len(first), b"<%s>", b"snake")
    assert size >= len(first)
    second = c.create_string_buffer(size + 1)
    assert fn(second, len(second), b"<%s>", b"snake") == size
    assert second.raw == b"<snake>\0" and second.raw[:2] == first.raw[:2]
