import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
obj, ptr = c.py_object, c.c_void_p


def fn(name, result, *args):
    f = getattr(lib, name)
    f.argtypes, f.restype = args, result
    return f


entry = fn("inspect_method", ptr, c.c_uint)
echo = fn("inspect_echo", ptr)()
flags = fn("client_flags", c.c_int, obj)
code = fn("client_code", ptr, obj)
self_of = fn("client_self", ptr, obj)
new = fn("client_new", obj, ptr, ptr)
extended = fn("client_extended", obj, ptr, ptr, ptr)
macro = fn("client_macro", obj, ptr, ptr)
macro_ex = fn("client_macro_ex", obj, ptr, ptr, ptr)
method = fn("client_method", obj, ptr, ptr, ptr, ptr)
direct = fn("client_direct", obj, obj, obj)


class Owner:
    pass


value, owner, module = object(), Owner(), Owner()
for make in [new, macro]:
    f = make(entry(0), id(owner))
    assert f.__name__ == "echo" and f.__doc__ == "Return the input."
    assert flags(f) == 8 and code(f) == echo and self_of(f) == id(owner)
    assert direct(f, value) is f(value) is value
    assert make(entry(1), id(owner))() is owner
    assert self_of(make(entry(1), None)) is None
    assert direct(make(entry(0), None), value) is value

for make in [extended, macro_ex]:
    f = make(entry(0), id(owner), id(module))
    assert f.__module__ is module and f.__self__ is owner
    assert direct(f, None) is None
    assert make(entry(5), None, None)(1, 2) == (1, 2)
    assert make(entry(6), None, None)(1, a=2) == ((1,), {"a": 2})
    assert make(entry(7), None, None)(5, 4, 3) == 3
    assert make(entry(8), None, None)(x=1, y=2) == ("x", "y")
del f

f = method(entry(3), id(owner), id(module), id(Owner))
assert f(value, key=owner) is Owner
assert self_of(f) == id(owner) and flags(f) == 642
del f
g = new(entry(2), id(owner))
assert self_of(g) is None and flags(g) == 36 and g() is None
ref = weakref.ref(owner)
del owner
gc.collect()
assert ref() is not None
del g
gc.collect()
assert ref() is None

for invalid in (
    lambda: new(entry(4), None),
    lambda: extended(entry(3), None, None),
    lambda: method(entry(0), None, None, id(Owner)),
    lambda: code(value), lambda: flags(value), lambda: self_of(value),
):
    try:
        invalid()
    except SystemError:
        pass
    else:
        raise AssertionError("expected invalid method or argument")


# The outer call holds the callable and its arguments across reentry.
# The inner Python callback can mutate the world on either exit.
relay = new(entry(9), None)
echo_fn = new(entry(0), None)
events = []
original = LookupError("relay")


def success():
    events.append("called")
    return echo_fn(value)


def failure():
    events.append("raised")
    raise original


def through_native(callback):
    return relay(callback)


before = sys.getrefcount(value)
result = through_native(success)
assert result is value and sys.getrefcount(value) == before + 1
del result
assert sys.getrefcount(value) == before
assert through_native(lambda: None) is None
assert through_native(lambda: relay) is relay
assert through_native(lambda: through_native(success)) is value
try:
    through_native(failure)
except LookupError as caught:
    assert caught is original
else:
    raise AssertionError("callback exception was lost")
assert events == ["called", "called", "raised"]
assert sys.getrefcount(value) == before
