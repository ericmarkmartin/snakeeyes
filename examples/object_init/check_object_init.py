"""Observe payload writes and ownership transfers on dedicated plain types."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, count = c.py_object, c.c_void_p, c.c_ssize_t


def bind(name, result, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, args
    return f


make = bind("make_fixture", obj, c.c_int)
block = bind("filled_block", ptr, c.c_size_t)
observed = bind("observed_count", count)
size = bind("observed_size", count, obj)
init = bind("client_init", obj, ptr, obj)
init_var = bind("client_init_var", obj, ptr, obj, count)
alloc = bind("client_generic_alloc", obj, obj, count)
new = bind("client_generic_new", obj, obj, ptr, ptr)
fixed = bind("client_allocate_fixed", obj, obj)
empty, payload, items, custom = map(make, range(4))

for f, cls, args in [(init, payload, ()), (init_var, items, (3,))]:
    try:
        f(None, cls, *args)
    except MemoryError:
        pass
    else:
        raise AssertionError("NULL input must report allocation failure")

before = sys.getrefcount(empty)
x = fixed(empty)
assert type(x) is empty and sys.getrefcount(empty) == before + 1
del x
assert sys.getrefcount(empty) == before

before = sys.getrefcount(payload)
p = block(24)
x = init(p, payload)
assert id(x) == p and type(x) is payload and c.string_at(p + 16, 8) == b"V" * 8
y = alloc(payload, 0)
assert type(y) is payload and c.string_at(id(y) + 16, 8) == bytes(8)
del x, y
assert sys.getrefcount(payload) == before

before = sys.getrefcount(items)
for n in (0, 1, 7, 8, 9, 63):
    p = block(24 + n)
    x = init_var(p, items, n)
    assert id(x) == p and type(x) is items and size(x) == n
    assert c.string_at(p + 24, n) == b"V" * n
    y = alloc(items, n)
    assert type(y) is items and size(y) == n
    assert c.string_at(id(y) + 24, n + 1) == bytes(n + 1)
    del x, y
assert sys.getrefcount(items) == before

args, kwargs = (123,), {"ignored": True}
assert observed() == -1
x = new(custom, id(args), id(kwargs))
assert type(x) is custom and observed() == 0 and size(x) == 0
y = new(items, None, None)
assert type(y) is items and size(y) == 0
