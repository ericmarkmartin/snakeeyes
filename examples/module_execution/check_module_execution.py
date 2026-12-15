"""Execute slots, repeated calls, partial state and reference cleanup."""

import ctypes as c
import sys
from types import ModuleType, SimpleNamespace

lib = c.PyDLL(sys.argv[1])


def entry(name, result, *inputs):
    fn = getattr(lib, name)
    fn.argtypes = inputs
    fn.restype = result
    return fn


ptr, obj = c.c_void_p, c.py_object
record = entry("inspect_record", ptr, c.c_uint)
state = entry("inspect_state", ptr, obj)
frees = entry("inspect_frees", c.c_uint)
error = entry("inspect_error", obj, obj, ptr)
execute = entry("client_exec", c.c_int, obj, ptr)
load = entry("client_load", obj, ptr, obj)
empty, negative, ordered, failure, silent, mismatch, invalid, create, ignored = map(record, range(9))

module = ModuleType("marker")
assert execute(module, negative) == 0 and state(module) is None
assert execute(module, empty) == 0 and state(module) is not None
marker = state(module)
assert error(module, empty) is None and state(module) == marker

nameless = ModuleType("changed")
del nameless.__name__
assert type(error(nameless, ordered)) is SystemError
nameless.__name__ = 5
assert type(error(nameless, empty)) is SystemError
nameless.__name__ = "\ud800"
assert type(error(nameless, ordered)) is UnicodeEncodeError
assert state(nameless) is None and type(error(object(), empty)) is TypeError

repeated = ModuleType("repeated")
assert execute(repeated, ordered) == 0
memory = state(repeated)
assert memory and c.string_at(memory, 8) == bytes([12]) + bytes(7)
assert error(repeated, ordered) is None
assert state(repeated) == memory and c.string_at(memory, 1) == bytes([1212 % 256])
assert execute(repeated, negative) == 0 and state(repeated) == memory

partial = ModuleType("partial")
assert type(error(partial, failure)) is IndexError
assert c.string_at(state(partial), 1) == bytes([1])
other = ModuleType("other")
assert type(error(other, invalid)) is SystemError
assert c.string_at(state(other), 1) == bytes([2])
assert error(other, ignored) is None
assert c.string_at(state(other), 1) == bytes([22])
assert error(other, create) is None
assert c.string_at(state(other), 1) == bytes([221])
assert type(error(other, silent)) is SystemError
unreported = error(other, mismatch)
assert type(unreported) is SystemError and type(unreported.__cause__) is LookupError

spec = SimpleNamespace(name="loaded")
start = frees()
try:
    load(create, spec)
except ValueError as exc:
    assert exc.args == ("creation failed",)
else:
    raise AssertionError("missing creation failure")
assert frees() == start

try:
    load(failure, spec)
except IndexError as exc:
    assert exc.args == ("failed callback",)
else:
    raise AssertionError("missing execution failure")
assert frees() == start + 1

success = load(ordered, spec)
assert success.__name__ == "loaded" and c.string_at(state(success), 8) == bytes([12]) + bytes(7)
assert frees() == start + 1
del success
assert frees() == start + 2
