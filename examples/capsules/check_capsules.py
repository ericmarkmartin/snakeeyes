"""Check capsule lifetimes, name matching, errors, and module traversal."""
import ctypes as c
import sys
from types import ModuleType, SimpleNamespace

lib = c.PyDLL(sys.argv[1])
ptr, obj, string, status = c.c_void_p, c.py_object, c.c_char_p, c.c_int


def function(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn


def fails(error, fn, *args):
    try:
        fn(*args)
    except error as exc:
        return exc
    raise AssertionError(f"expected {error} from {fn.__name__}")


new = function("client_capsule", obj, ptr, string, ptr)
valid = function("client_capsule_valid", status, obj, string)
get_pointer = function("client_pointer", ptr, obj, string)
find = function("client_find", ptr, obj, string)
get_name = function("client_name", ptr, obj)
get_context = function("client_context", ptr, obj)
get_destructor = function("client_destructor", ptr, obj)
set_pointer = function("client_set_pointer", status, obj, ptr)
set_name = function("client_set_name", status, obj, string)
set_context = function("client_set_context", status, obj, ptr)
set_destructor = function("client_set_destructor", status, obj, ptr)
load = function("client_capsule_import", ptr, string, status)
destructor = function("inspect_destructor", ptr, status)
count = function("inspect_count", status, status)
last_context = function("inspect_context", ptr)
with_error = function("inspect_valid_error", status, obj, string, obj)

data, next_data, context = c.c_int(125), c.c_int(150), c.c_int(37)
p, q, r = map(c.addressof, (data, next_data, context))
first, second = destructor(0), destructor(1)
assert first != second and count(0) == count(1) == 0
fails(ValueError, new, None, None, first)
for bad in [obj(), None, "no capsule", 0]:
    assert valid(bad, None) == 0 and find(bad, None) is None
    fails(ValueError, get_pointer, bad, None)
    for fn in [get_name, get_context, get_destructor]:
        fails(ValueError, fn, bad)
    for fn in [set_name, set_context, set_destructor, set_pointer]:
        fails(ValueError, fn, bad, None)

cap = new(p, None, None)
assert valid(cap, None) == 1 and find(cap, None) == p
assert valid(cap, b"") == 0 and find(cap, b"") is None
assert get_name(cap) is get_destructor(cap) is get_context(cap) is None
assert set_context(cap, r) == 0 and get_context(cap) == r
assert set_context(cap, None) == 0 and get_context(cap) is None
assert set_pointer(cap, q) == 0 and get_pointer(cap, None) == q
fails(ValueError, set_pointer, cap, None)
assert get_pointer(cap, None) == q

# The name buffers stay alive until after the capsule is destroyed.
label = b"snakeeyes_capsules.sub.item"
buf, same = c.create_string_buffer(label), c.create_string_buffer(label)
assert c.addressof(buf) != c.addressof(same)
assert set_name(cap, buf) == 0 and get_name(cap) == c.addressof(buf)
assert valid(cap, same) == 1 and find(cap, same) == q
assert get_pointer(cap, same) == q and get_pointer(cap, label + b"\0tail") == q
for wrong in [None, b"", b"snakeeyes_capsules.sub.Item"]:
    assert valid(cap, wrong) == 0 and find(cap, wrong) is None
    fails(ValueError, get_pointer, cap, wrong)
error = RuntimeError("pending")
assert with_error(cap, same, error) == 1 and with_error(cap, None, error) == 0

# Only the first component uses module import. Subsequent names are
# resolved as attributes and may run arbitrary code.
module = ModuleType("snakeeyes_capsules")
module.sub = SimpleNamespace(item=cap)
sys.modules[module.__name__] = module
try:
    for flag in [0, 1, -1]:
        assert load(label, flag) == q
    assert set_name(cap, None) == 0
    fails(AttributeError, load, label, 1)
    assert set_name(cap, buf) == 0
    del module.sub
    calls = []

    def dynamic(key):
        calls.append(key)
        if key == "sub":
            assert set_pointer(cap, p) == 0
            return SimpleNamespace(item=cap)
        raise error

    module.__getattr__ = dynamic
    assert load(label, 0) == p and calls == ["sub"]
    assert fails(RuntimeError, load, b"snakeeyes_capsules.bad", 1) is error
finally:
    del sys.modules[module.__name__]
fails(ImportError, load, b"snakeeyes_no_such_module.name", 0)

# Replacing a destructor does not run it. Only the final one is invoked.
temporary = new(p, buf, first)
assert get_destructor(temporary) == first
assert set_context(temporary, r) == 0
assert set_destructor(temporary, second) == 0 and get_destructor(temporary) == second
assert count(0) == count(1) == 0
del temporary
assert count(0) == 0 and count(1) == 1 and last_context() == r
assert set_destructor(cap, first) == 0 and set_destructor(cap, None) == 0
del cap
assert count(0) == 0 and count(1) == 1
