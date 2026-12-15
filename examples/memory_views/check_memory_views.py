"""The native caller keeps external data and any format strings alive."""
import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
ss, integer, ptr = c.c_ssize_t, c.c_int, c.c_void_p
vector = c.POINTER(ss)
READ, WRITE = 256, 512


class Buffer(c.Structure):
    _fields_ = [
        ("buf", ptr), ("obj", ptr), ("len", ss), ("itemsize", ss),
        ("readonly", integer), ("ndim", integer), ("format", ptr),
        ("shape", vector), ("strides", vector), ("suboffsets", vector),
        ("internal", ptr),
    ]


def bind(name, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = c.py_object, args
    return f


def fails(error, f, *args):
    try:
        f(*args)
    except error:
        return
    raise AssertionError(f)


of = bind("client_from_object", c.py_object)
raw_view = bind("client_from_memory", ptr, ss, integer)
of_buffer = bind("client_from_buffer", c.POINTER(Buffer))
contiguous = bind("client_contiguous", c.py_object, integer, c.c_char)
shared = bind("client_shared", c.py_object)

raw = (c.c_ubyte * 6)(*range(6))
with raw_view(raw, 6, READ) as r, raw_view(raw, 6, WRITE) as w:
    assert r.readonly and not w.readonly
    assert r.obj is w.obj is None and r.format == w.format == "B"
    assert r.strides == w.strides == (1,) and r.shape == w.shape == (6,)
    w[3] = 57
    assert r[3] == raw[3] == 57
    fails(TypeError, r.__setitem__, 0, 1)
with raw_view(raw, 0, READ) as empty:
    assert empty.nbytes == 0 and empty.shape == (0,)
raw[:] = range(6)


class Owner:
    pass


owner = Owner()
ref = weakref.ref(owner)
v = Buffer(buf=c.addressof(raw), obj=id(owner), len=6, itemsize=1, ndim=2,
           shape=(ss * 2)(2, 3), readonly=1)
with of_buffer(v) as mv:
    v.obj = None
    del owner
    gc.collect()
    assert ref() is None and mv.obj is None
    v.shape[0] = 77
    assert mv.shape == (2, 3) and mv.strides == (3, 1)
    assert mv.readonly and mv.format == "B" and mv.tolist() == [[0, 1, 2], [3, 4, 5]]
with of_buffer(Buffer(buf=c.addressof(raw), len=6, itemsize=1, ndim=1)) as mv:
    assert mv.shape == (6,) and mv.strides == (1,)
with of_buffer(Buffer(buf=c.addressof(raw), len=1, itemsize=1, ndim=0)) as mv:
    assert mv.shape == () and mv[()] == raw[0]
fmt = c.create_string_buffer(b"H")
words = (c.c_uint16 * 3)(65535, 256, 42)
v = Buffer(buf=c.addressof(words), len=6, itemsize=2, format=c.addressof(fmt), ndim=1)
with of_buffer(v) as mv:
    assert mv.format == "H" and mv.shape == (3,) and mv.strides == (2,)
    assert mv.tolist() == list(words)
    mv[2] = 256
    assert words[2] == 256

fails(ValueError, of_buffer, Buffer())
fails(ValueError, of_buffer, Buffer(buf=c.addressof(raw), len=1, itemsize=1, ndim=65,
                                   shape=(ss * 65)(*[1] * 65)))

data = bytearray(b"abcdef")
with contiguous(data, READ, b"C") as direct:
    assert direct.obj is data and not direct.readonly
    direct[0] = ord("A")
    assert data == b"Abcdef"
with contiguous(data, WRITE, b"F") as direct:
    assert direct.obj is data
with memoryview(data)[::2] as sliced:
    for order in (b"C", b"F", b"A"):
        with contiguous(sliced, READ, order) as copied:
            assert isinstance(copied.obj, bytes) and copied.readonly and copied.tobytes() == b"Ace"
            data[0] = ord("a")
            assert copied.tobytes() == b"Ace"
            data[0] = ord("A")
        fails(BufferError, contiguous, sliced, WRITE, order)
with memoryview(data).cast("B", shape=(2, 3)) as matrix:
    with contiguous(matrix, READ, b"F") as column:
        assert column.f_contiguous and not column.c_contiguous and column.readonly
        assert column.strides == (1, 2) and column.tolist() == matrix.tolist()
        with contiguous(column, READ, b"A") as alias:
            assert alias.obj is column.obj and alias.strides == (1, 2)
fails(ValueError, of, matrix)
fails(ValueError, shared, matrix)
fails(BufferError, contiguous, b"abc", WRITE, b"A")
fails(TypeError, shared, 4)

events = []


class Provider:
    def __buffer__(self, flags):
        events.append(flags)
        return memoryview(data)

    def __release_buffer__(self, view):
        events.append("release")


provider = Provider()
parent = of(provider)
child = shared(parent)
assert events == [284]
parent.release()
assert events == [284] and child.tobytes() == data
fails(BufferError, data.append, 1)
child.release()
assert events == [284, "release"]
data.append(1)
events.clear()
with shared(provider) as active:
    assert events == [284]
assert events == [284, "release"]
