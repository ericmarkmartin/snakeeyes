import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
ptr, obj, text, size = c.c_void_p, c.py_object, c.c_char_p, c.c_ssize_t
out = c.POINTER(ptr)


def fn(name, result, *types):
    f = getattr(lib, name)
    f.argtypes, f.restype = types, result
    return f


def raises(exc, f, *args):
    try:
        f(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


single = fn("client_object", c.c_int, ptr, text, out)
one = fn("client_tuple", c.c_int, obj, text, out)
pair = fn("client_pair", c.c_int, obj, text, out, out)
pair_v = fn("inspect_pair", c.c_int, obj, text, out, out)
unpack = fn("client_unpack", c.c_int, obj, text, size, size, out, out)
hold = fn("client_hold", obj, obj, text)

x, y, untouched = object(), object(), object()
args = (x,)
a, b = ptr(id(untouched)), ptr(id(untouched))
assert single(id(args), b"O", a) == 1 and a.value == id(args)
assert one(args, b"O", a) == 1 and a.value == id(x)
raises(TypeError, single, None, b"O", a)
raises(SystemError, single, id(args), b"|O", a)
raises(SystemError, one, x, b"O", a)
assert a.value == id(x)
assert one((), b"|O", a) == 1 and a.value == id(x)

for parse in (pair, pair_v):
    a.value = b.value = id(untouched)
    raises(TypeError, parse, (), b"O|O:name", a, b)
    raises(TypeError, parse, (x, y, x), b"OO;bad arity", a, b)
    raises(SystemError, parse, [x, y], b"OO", a, b)
    assert a.value == b.value == id(untouched)
    assert parse((), b"|OO", a, b) == 1
    assert a.value == b.value == id(untouched)
    assert parse((x,), b"O|O", a, b) == 1
    assert a.value == id(x) and b.value == id(untouched)
    count = sys.getrefcount(x)
    assert parse((x, x), b"OO", a, b) == 1
    assert a.value == b.value == id(x) and sys.getrefcount(x) == count
    assert parse((None, y), b"OO", a, b) == 1
    assert a.value == id(None) and b.value == id(y)

a.value = b.value = id(untouched)
assert unpack((), None, 0, 2, a, b) == 1
assert a.value == b.value == id(untouched)
assert unpack(args, b"probe", 1, 2, a, b) == 1
assert a.value == id(x) and b.value == id(untouched)
raises(TypeError, unpack, args, None, 2, 2, a, b)
raises(SystemError, unpack, x, b"probe", 0, 2, a, b)
assert a.value == id(x) and b.value == id(untouched)
assert unpack((y, x), None, 0, 2, a, b) == 1
assert a.value == id(y) and b.value == id(x)


class Value:
    pass


held = hold((Value(),), b"O:only")
ref = weakref.ref(held)
gc.collect()
assert ref() is held
del held
gc.collect()
assert ref() is None
assert hold((None,), b"O") is None
raises(TypeError, hold, (), b"O")
raises(TypeError, hold, args + args, b"O")
