"""Compare the exported stride helpers with independent coordinate arithmetic."""
import ctypes as c
from itertools import product
from math import prod
import struct
import sys

lib = c.PyDLL(sys.argv[1])
ss, integer, ptr = c.c_ssize_t, c.c_int, c.c_void_p
vector = c.POINTER(ss)


class Buffer(c.Structure):
    _fields_ = [
        ("buf", ptr), ("obj", ptr), ("len", ss), ("itemsize", ss),
        ("readonly", integer), ("ndim", integer), ("format", ptr),
        ("shape", vector), ("strides", vector), ("suboffsets", vector),
        ("internal", ptr),
    ]


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes, fn.restype = args, result
    return fn


def array(values):
    return (ss * len(values))(*values)


view = c.POINTER(Buffer)
fill = bind("client_strides", None, integer, vector, vector, integer, c.c_char)
contiguous = bind("client_contiguous", integer, view, c.c_char)
pointer = bind("client_pointer", ptr, view, vector)
read = bind("client_read", c.c_ubyte, view, vector)
size = bind("client_format_size", ss, c.c_char_p)

for rank in range(5):
    for shape in product((0, 1, 2, 3), repeat=rank):
        vec = array(shape)
        for width in (1, 4):
            for order in (b"C", b"F", b"A"):
                strides = array([-1] * rank)
                fill(rank, vec, strides, width, order)
                expected = [
                    width * prod(shape[:i] if order == b"F" else shape[i + 1:])
                    for i in range(rank)
                ]
                assert list(strides) == expected
                v = Buffer(len=prod(shape) * width, itemsize=width, ndim=rank,
                           shape=vec if rank else None, strides=strides if rank else None)
                both = v.len == 0 or sum(n > 1 for n in shape) <= 1
                assert contiguous(v, b"A") == 1
                assert contiguous(v, b"C") == (order != b"F" or both)
                assert contiguous(v, b"F") == (order == b"F" or both)
                assert contiguous(v, b"?") == 0
                v.strides = None
                assert contiguous(v, b"C") == 1 and contiguous(v, b"F") == both

raw = (c.c_ubyte * 12)(*range(12))
base = c.addressof(raw)
v = Buffer(buf=base + 8, len=12, itemsize=1, ndim=2, shape=array([3, 4]), strides=array([-4, 1]))
assert not contiguous(v, b"A")
for i, j in product(range(3), range(4)):
    at = 8 - 4 * i + j
    assert pointer(v, array([i, j])) == base + at
    assert read(v, array([i, j])) == raw[at]

v = Buffer(buf=base, len=1, itemsize=1, ndim=0)
assert pointer(v, None) == base and read(v, None) == raw[0]
v = Buffer(buf=base, len=3, itemsize=1, ndim=2, shape=array([3, 1]), strides=array([1, -42]))
assert contiguous(v, b"F") and contiguous(v, b"C")

rows = (ptr * 2)(base + 4, base)
v = Buffer(buf=c.addressof(rows), len=6, itemsize=1, ndim=2, shape=array([2, 3]),
           strides=array([c.sizeof(ptr), 1]), suboffsets=array([1, -1]))
for i, j in product(range(2), range(3)):
    at = (1 - i) * 4 + 1 + j
    assert pointer(v, array([i, j])) == base + at
    assert read(v, array([i, j])) == raw[at]
v.shape, v.len = array([0, 3]), 0
assert not any(contiguous(v, order) for order in (b"C", b"F", b"A"))

for fmt in (b"", b"@bl", b">3I", b"=i", b"12s", b"B", b"@n"):
    assert size(fmt) == struct.calcsize(fmt)
for fmt, error in [(b"/", struct.error), (b"\xff", UnicodeDecodeError)]:
    try:
        size(fmt)
    except error:
        pass
    else:
        raise AssertionError(fmt)

original = struct.calcsize
try:
    for result in (-2, -1, 0, 7):
        struct.calcsize = lambda fmt: result
        assert size(b"not a format") == result
    for result, error in [(None, TypeError), (sys.maxsize + 1, OverflowError),
                          (-sys.maxsize - 2, OverflowError)]:
        struct.calcsize = lambda fmt: result
        try:
            size(b"B")
        except error:
            pass
        else:
            raise AssertionError(result)
finally:
    struct.calcsize = original
