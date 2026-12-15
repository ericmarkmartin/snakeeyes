import ctypes as c
import gc
import sys
import warnings
import weakref

lib = c.PyDLL(sys.argv[1])
ptr, obj = c.c_void_p, c.py_object


def fn(name, restype, *args):
    f = getattr(lib, name)
    f.argtypes, f.restype = args, restype
    return f


def raises(exc, f, *args):
    try:
        f(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


entry = fn("inspect_member", ptr, c.c_uint)
get = fn("client_get", obj, ptr, ptr)
put = fn("client_set", c.c_int, ptr, ptr, ptr)
both = fn("client_set_get", obj, ptr, ptr, ptr)
read_back = fn("client_read_back", c.c_long, ptr, ptr, ptr)


class Index:
    def __index__(self):
        return 27


index = Index()
types = {
    0: c.c_short, 1: c.c_int, 2: c.c_long, 8: c.c_byte, 9: c.c_ubyte,
    10: c.c_ushort, 11: c.c_uint, 12: c.c_ulong, 17: c.c_longlong,
    18: c.c_ulonglong, 19: c.c_ssize_t,
}
for code, ctype in types.items():
    cell = ctype(9)
    p, d = c.byref(cell), entry(code)
    assert get(p, d) == 9
    assert both(p, d, id(31)) == cell.value == 31
    if code == 19:
        raises(TypeError, put, p, d, id(index))
        assert cell.value == -1
    else:
        assert both(p, d, id(index)) == 27
    cell.value = 17
    big = 2**90
    raises(OverflowError, both, p, d, id(big))
    assert cell.value == (-1 if code in (2, 17, 19) else 17)
    raises(TypeError, put, p, d, None)

cell = c.c_long(77)
p = c.byref(cell)
assert read_back(p, entry(2), id(-1)) == -1
cell.value = 77
raises(TypeError, read_back, p, entry(2), id(None))
assert cell.value == -1
raises(AttributeError, put, p, entry(21), None)
raises(SystemError, put, p, entry(22), None)
raises(SystemError, get, p, entry(22))
raises(SystemError, get, p, entry(15))
raises(SystemError, put, p, entry(15), id(1))
assert get(p, entry(20)) is None
assert cell.value == -1

with warnings.catch_warnings():
    warnings.simplefilter("error", RuntimeWarning)
    for code, n in [(0, 32768), (1, 2**31), (8, 255), (9, -1), (10, -1),
                    (11, -1), (11, 2**32), (12, -1), (18, -1)]:
        cell = types[code](3)
        raises(RuntimeWarning, put, c.byref(cell), entry(code), id(n))
        assert cell.value == types[code](n).value

for code, ctype in [(3, c.c_float), (4, c.c_double)]:
    cell = ctype()
    assert both(c.byref(cell), entry(code), id(2.5)) == 2.5
    raises(TypeError, put, c.byref(cell), entry(code), id(None))
    assert cell.value == (2.5 if code == 3 else -1)

flag = c.c_byte(-3)
assert get(c.byref(flag), entry(14)) is True
assert both(c.byref(flag), entry(14), id(False)) is False
raises(TypeError, put, c.byref(flag), entry(14), id(1))
ch = c.c_char()
assert both(c.byref(ch), entry(7), id("\0")) == "\0"
assert both(c.byref(ch), entry(7), id("a")) == "a"
raises(TypeError, put, c.byref(ch), entry(7), id("é"))
assert ch.value == b"a"
ch.value = b"\xff"
raises(UnicodeDecodeError, get, c.byref(ch), entry(7))
s = c.c_char_p()
assert get(c.byref(s), entry(5)) is None
s.value = b"word"
in_place = c.create_string_buffer(b"word")
for p, d in [(c.byref(s), entry(5)), (in_place, entry(13))]:
    assert get(p, d) == "word"
    raises(TypeError, put, p, d, id("replacement"))

record = fn("inspect_record", obj)()()
p, strict, legacy = id(record), entry(16), entry(6)
assert get(p, legacy) is None and put(p, legacy, None) == 0
raises(AttributeError, get, p, strict)
raises(AttributeError, put, p, strict, None)
assert both(p, strict, id(None)) is None
assert put(p, strict, None) == 0
seen = []
marker, replacement = object(), object()


class Final:
    def __del__(self):
        seen.append(get(p, strict))
        put(p, strict, id(replacement))


old = Final()
ref = weakref.ref(old)
assert put(p, strict, id(old)) == 0
del old
gc.collect()
assert ref() is not None
assert both(p, strict, id(marker)) is replacement
assert ref() is None and seen == [marker]
assert put(p, legacy, None) == 0
raises(AttributeError, get, p, strict)
