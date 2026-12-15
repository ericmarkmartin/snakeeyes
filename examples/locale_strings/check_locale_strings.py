"""Exercise both allocation domains in a preinitialized UTF-8 interpreter."""
import ctypes as c
import random
import subprocess
import sys

if not sys.flags.utf8_mode:
    subprocess.run([sys.executable, "-X", "utf8", __file__, sys.argv[1]], check=True)
    raise SystemExit(0)

lib = c.PyDLL(sys.argv[1])
ptr, size = c.c_void_p, c.c_size_t
maximum = size(-1).value


def bind(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = args
    return fn


decode = bind(lib, "client_decode", ptr, c.c_char_p, c.POINTER(size))
encode = bind(lib, "client_encode", ptr, c.c_wchar_p, c.POINTER(size))
roundtrip = bind(lib, "client_roundtrip", ptr, c.c_char_p)
discard = bind(lib, "client_discard", None, c.c_char_p)
raw_free = bind(c.pythonapi, "PyMem_RawFree", None, ptr)
mem_free = bind(c.pythonapi, "PyMem_Free", None, ptr)


def check(raw):
    data = raw.partition(b"\0")[0]
    expected = data.decode("utf-8", "surrogateescape")
    count = size(42)
    wide = decode(raw, c.byref(count))
    try:
        assert wide and count.value == len(expected)
        assert c.wstring_at(wide, count.value + 1) == expected + "\0"
        position = size(42)
        copied = encode(c.cast(wide, c.c_wchar_p), c.byref(position))
        try:
            assert copied and position.value == maximum
            assert c.string_at(copied, len(data) + 1) == data + b"\0"
        finally:
            mem_free(copied)
    finally:
        raw_free(wide)
    copied = roundtrip(raw)
    try:
        assert copied and c.string_at(copied) == data
    finally:
        mem_free(copied)
    discard(raw)


for raw in [b"", b"abc", "café🐍".encode(), b"abc\0tail", bytes(range(1, 256)),
            b"\xed\xa0\x80", b"\xe2\x82", b"\xf4\x90\x80\x80", b"\xf0\x80\x81\xbf",
            b"\xc0\x80", b"\xf0\x9f\x90\x8d\xff", b"\xc3\xc3\xa9"]:
    check(raw)
rng = random.Random(31315)
for _ in range(100):
    check(rng.randbytes(64))

for data, index in [("\ud800", 0), ("ok\udc7f", 2), ("\udc80\udcff\udfff", 2),
                    ("🐍\udc00", 1), ("abc\ud800\udc00", 3)]:
    position = size(123)
    assert not encode(data, c.byref(position))
    assert position.value == index
    assert not encode(data, None)
