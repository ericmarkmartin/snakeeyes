"""Exercise inherited module lookup, borrowed references and extension bytes."""
import ctypes
import sys
import types

lib = ctypes.PyDLL(sys.argv[1])
ptr = ctypes.c_void_p
obj = ctypes.py_object
integer = ctypes.c_int


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = args
    return fn


slot = bind("client_type_slot", ptr, obj, integer)
module = bind("client_type_module", ptr, obj)
by_def = bind("client_type_module_by_def", ptr, obj, ptr)
state = bind("client_type_state", ptr, obj)
data = bind("client_type_data", ptr, obj, obj)
size = bind("client_type_data_size", ctypes.c_ssize_t, obj)
clear_cache = bind("client_clear_cache", ctypes.c_uint)
modified = bind("client_modified", None, obj)
promote = bind("client_type_module_ref", obj, obj)
initial = bind("client_data_initial", ctypes.c_ubyte, obj, obj)
definition = bind("module_def", ptr, integer)
make_module = bind("make_module", obj)
make_class = bind("make_class", obj, obj)
get_state = bind("get_state", ptr, obj)
new = bind("new_slot", integer)()
empty = bind("empty_slot", integer)()

m = make_module()
base = make_class(m)


class Derived(base):
    pass


def fails(error, function, *args):
    try:
        function(*args)
    except error:
        return
    raise AssertionError((function, args))


before = sys.getrefcount(m)
assert module(base) == id(m)
assert by_def(base, definition(1)) == id(m)
assert by_def(Derived, definition(1)) == id(m)
assert sys.getrefcount(m) == before
owned = promote(base)
assert owned is m and sys.getrefcount(m) == before + 1
del owned
assert sys.getrefcount(m) == before

assert state(base) == get_state(m) != 0
for cls in (Derived, object, str):
    for direct in (module, state, promote):
        fails(TypeError, direct, cls)
    fails(TypeError, by_def, cls, definition(0))
fails(TypeError, by_def, base, definition(0))
plain = types.ModuleType("plain")
ordinary = make_class(plain)
assert module(ordinary) == id(plain)
assert state(ordinary) is None

assert slot(base, new) == bind("expected_new", ptr)()
assert slot(base, empty) is None
assert slot(list, empty)
for key in (-1, 0, 82, 2**31 - 1):
    fails(SystemError, slot, base, key)

for item in (base(), Derived()):
    assert size(base) == 32
    start = data(item, base)
    assert start == id(item) + 16
    assert initial(item, base) == 0
    storage = (ctypes.c_ubyte * size(base)).from_address(start)
    storage[0], storage[-1] = 37, 99
    assert initial(item, base) == 37
    assert data(item, base) == start and storage[31] == 99

base.label = 9
assert Derived.label == 9
modified(base)
assert Derived.label == 9
assert 0 <= clear_cache() < 2**32
assert Derived.label == 9
