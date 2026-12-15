"""Check allocation domains, zeroing, growth, shrinkage and overflow handling."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
size = ctypes.c_size_t
ptr = ctypes.c_void_p
limit = sys.maxsize
oversize = limit + 1
maximum = 2 * limit + 1
assert ctypes.sizeof(size) == 8


def function(name, result, *args):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


keep = function("resize_or_keep", ptr, ptr, size)
read_zero = function("read_zero", ctypes.c_int)
assert read_zero() == 0

for domain in ("raw", "mem", "obj"):
    allocate = function(domain + "_malloc", ptr, size)
    calloc = function(domain + "_calloc", ptr, size, size)
    resize = function(domain + "_realloc", ptr, ptr, size)
    free = function(domain + "_free", None, ptr)

    assert allocate(oversize) is None
    assert resize(None, maximum) is None
    assert calloc(limit, 2) is None
    assert calloc(1 << 63, 2) is None
    assert calloc(2, maximum) is None
    free(None)
    # Distinct live allocations even for zero total extent.
    empty = [allocate(0), calloc(0, 17), calloc(2, 0), resize(None, 0)]
    assert all(empty) and len(set(empty)) == len(empty)
    for p in empty:
        free(p)

    for n, k in ((1, 1), (32, 4), (7, 109), (80, 32)):
        p = calloc(n, k)
        assert p and ctypes.string_at(p, n * k) == bytes(n * k)
        free(p)

    for allocate_bytes in (allocate, lambda n: resize(None, n)):
        data = bytes(i % 251 for i in range(512))
        p = allocate_bytes(len(data))
        assert p
        ctypes.memmove(p, data, len(data))
        assert resize(p, oversize) is None
        assert ctypes.string_at(p, len(data)) == data
        p = resize(p, 4096)
        assert p and ctypes.string_at(p, len(data)) == data
        p = resize(p, 71)
        assert p and ctypes.string_at(p, 71) == data[:71]
        p = resize(p, 0)
        assert p
        free(p)

    if domain == "mem":
        p = allocate(8)
        assert p
        ctypes.memmove(p, b"contents", 8)
        assert keep(p, maximum) == p
        assert ctypes.string_at(p, 8) == b"contents"
        p = keep(p, 4096)
        assert p and ctypes.string_at(p, 8) == b"contents"
        free(p)
        assert keep(None, maximum) is None
