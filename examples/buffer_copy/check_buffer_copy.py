import ctypes as c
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


def bind(name, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = integer, args
    return f


def fails(error, f, *args):
    try:
        f(*args)
    except error:
        return
    raise AssertionError(f)


view = c.POINTER(Buffer)
gather = bind("client_gather", ptr, view, ss, c.c_char)
scatter = bind("client_scatter", view, ptr, ss, c.c_char)
cycle = bind("client_roundtrip", view, ptr, ss)
copy = bind("client_copy", c.py_object, c.py_object)
byte = c.c_ubyte
raw = (byte * 20)(*range(20))
tmp = (byte * 16)(*[255] * 16)
v = Buffer(buf=c.addressof(raw), len=12, itemsize=2, ndim=2,
           shape=(ss * 2)(2, 3), strides=(ss * 2)(8, 2))
for order in (b"C", b"F", b"A"):
    offsets = [0, 2, 4, 8, 10, 12] if order != b"F" else [0, 8, 2, 10, 4, 12]
    raw[:] = range(20)
    assert gather(tmp, v, 12, order) == 0
    assert list(tmp[:12]) == [n + i for n in offsets for i in range(2)]
    for count in range(17):
        tmp[:] = range(40, 56)
        raw[:] = range(20)
        expected = list(raw)
        for k, n in enumerate(offsets[:count // 2]):
            expected[n:n+2] = tmp[2*k:2*k+2]
        assert scatter(v, tmp, count, order) == 0
        assert list(raw) == expected
    before = list(raw)
    assert cycle(v, tmp, 12) == 0 and list(raw) == before
    saved = list(tmp)
    for size in (0, 11, 13):
        fails(ValueError, cycle, v, tmp, size)
        assert list(tmp) == saved and list(raw) == before

# F-contiguous physical order is preserved by 'A'. In the direct case
# a partial last item is copied, right up to the clipped byte count.
v.strides = (ss * 2)(2, 4)
raw[:] = range(20)
assert gather(tmp, v, 12, b"A") == 0 and list(tmp[:12]) == list(range(12))
assert gather(tmp, v, 12, b"C") == 0
assert list(tmp[:12]) == [0, 1, 4, 5, 8, 9, 2, 3, 6, 7, 10, 11]
for count in range(17):
    tmp[:] = range(40, 56)
    raw[:] = range(20)
    end = min(count, 12)
    assert scatter(v, tmp, count, b"F") == 0
    assert list(raw) == tmp[:end] + list(range(end, 20))

# Missing strides imply C order and must be reconstructed on a
# cross-order gather. A scalar uses no index arrays.
raw[:] = range(20)
v.strides = None
assert gather(tmp, v, 12, b"F") == 0
assert list(tmp[:12]) == [0, 1, 6, 7, 2, 3, 8, 9, 4, 5, 10, 11]
v = Buffer(buf=c.addressof(raw), len=2, itemsize=2, ndim=0)
assert cycle(v, tmp, 2) == 0 and tmp[:2] == raw[:2]

# Two indirect rows, both starting one byte past a pointer load.
rows = (ptr * 3)(c.addressof(raw) + 6, c.addressof(raw), None)
v = Buffer(buf=c.addressof(rows), len=6, itemsize=1, ndim=2,
           shape=(ss * 2)(2, 3), strides=(ss * 2)(c.sizeof(ptr), 1),
           suboffsets=(ss * 2)(1, -1))
assert cycle(v, tmp, 6) == 0 and tmp[:6] == [7, 8, 9, 1, 2, 3]
assert gather(tmp, v, 6, b"F") == 0 and tmp[:6] == [7, 1, 8, 2, 9, 3]

dst = bytearray(b"--------")
assert copy(dst, b"abc") == 0 and dst == b"abc-----"
source = bytearray(b"01234567")
assert copy(memoryview(dst)[::2], memoryview(source)[1::2]) == 0
assert dst == b"1b3-5-7-"
before = bytes(dst)
fails(BufferError, copy, dst, b"123456789")
fails(TypeError, copy, dst, object())
fails(BufferError, copy, b"abc", b"abc")
assert dst == before
dst.append(1)
source.append(1)

events = []


class Provider:
    def __init__(self, label, data):
        self.label = label
        self.data = data

    def __buffer__(self, flags):
        events.append((self.label, flags))
        if self.data is None:
            raise LookupError
        return memoryview(self.data)

    def __release_buffer__(self, view):
        events.append((self.label, "release"))


dest = Provider("dest", bytearray(4))
for payload in (b"hi", b"too long", None):
    src = Provider("src", payload)
    events.clear()
    if payload is None:
        fails(LookupError, copy, dest, src)
    elif len(payload) > 4:
        fails(BufferError, copy, dest, src)
    else:
        assert copy(dest, src) == 0 and dest.data == b"hi\0\0"
    expected = [("dest", 285), ("src", 284), ("dest", "release")]
    if payload is not None:
        expected.append(("src", "release"))
    assert events == expected
events.clear()
fails(TypeError, copy, dest, object())
assert events == []
