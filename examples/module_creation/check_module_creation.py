"""Definition layout, initialization order, callbacks and cleanup."""

import ctypes as c
import sys
import warnings
from types import ModuleType, SimpleNamespace

lib = c.PyDLL(sys.argv[1])


def entry(name, result, *inputs):
    fn = getattr(lib, name)
    fn.argtypes = inputs
    fn.restype = result
    return fn


def raises(kind, fn, *args):
    try:
        fn(*args)
    except kind as error:
        assert type(error) is kind
        return error
    raise AssertionError((kind, fn, args))


ptr, obj = c.c_void_p, c.py_object
record = entry("inspect_record", ptr, c.c_uint)
index = entry("inspect_index", c.c_ssize_t, ptr)
definition = entry("inspect_definition", ptr, obj)
state = entry("inspect_state", ptr, obj)
create = entry("client_create", obj, ptr, c.c_int)
legacy = entry("client_create_stable", obj, ptr)
multi = entry("client_from_spec", obj, ptr, obj, c.c_int)
build = entry("client_from_spec_stable", obj, ptr, obj)
(ordinary, zero, negative, empty, standard, custom, positive, hooks, execution,
 silent, pending, invalid, duplicate, gil, support, doc, bad_name) = map(record, range(17))

assert index(ordinary) == 0
first = legacy(ordinary)
assigned = index(ordinary)
assert assigned > 0 and definition(first) == ordinary
assert first.__name__ == "legacy" and first.__doc__ == "From the definition."
assert first.owner() is first and first.owner.__module__ is first.__name__
assert state(first) and c.string_at(state(first), 8) == bytes(8)
with warnings.catch_warnings():
    warnings.simplefilter("error")
    second = create(ordinary, 1013)
    assert second is not first and state(second) != state(first)
    assert index(ordinary) == assigned and definition(second) == ordinary
    assert state(legacy(zero)) is None and state(legacy(negative)) is None
    assert index(empty) == 0
    raises(RuntimeWarning, create, empty, 9)
    assert index(empty) > 0
    raises(SystemError, legacy, empty)
    raises(UnicodeDecodeError, legacy, doc)
    raises(UnicodeDecodeError, legacy, bad_name)
with warnings.catch_warnings(record=True) as emitted:
    warnings.simplefilter("always")
    assert create(zero, -7).__name__ == "zero"
    assert len(emitted) == 1 and emitted[0].category is RuntimeWarning


class Spec:
    reads = 0

    @property
    def name(self):
        self.reads += 1
        return "spec.package"


spec = Spec()
module = build(standard, spec)
assert spec.reads == 1 and module.__name__ == "spec.package"
assert module.__doc__ == "After allocation." and module.owner() is module
assert module.owner.__module__ is module.__name__ and definition(module) == standard
assert state(module) is None
assert definition(build(empty, spec)) == empty
assert definition(multi(zero, spec, 1013)) == zero
assert build(bad_name, spec).__name__ == "spec.package"
raises(UnicodeDecodeError, build, doc, spec)
with warnings.catch_warnings():
    warnings.simplefilter("error")
    raises(RuntimeWarning, multi, negative, spec, 9)
    raises(AttributeError, multi, negative, object(), 9)
    raises(UnicodeEncodeError, multi, negative, SimpleNamespace(name="\ud800"), 9)
raises(SystemError, build, negative, spec)
raises(TypeError, build, standard, SimpleNamespace(name=42))


class Broken:
    @property
    def name(self):
        raise ArithmeticError


raises(ArithmeticError, build, standard, Broken())

for d in invalid, duplicate, gil, support:
    # These tables must be rejected before their factory is consulted.
    raises(SystemError, build, d, spec)

spec.make = lambda: ModuleType("factory")
result = build(custom, spec)
assert result.__name__ == "factory" and definition(result) == custom
assert result.owner() is result and result.owner.__module__ == "spec.package"
spec.make = SimpleNamespace
result = build(custom, spec)
assert result.owner() is result and result.owner.__module__ == "spec.package"
assert result.__doc__ == "After custom creation."
for d in positive, hooks, execution, silent:
    raises(SystemError, build, d, spec)
error = raises(SystemError, build, pending, spec)
assert type(error.__cause__) is LookupError


def fail():
    raise ZeroDivisionError


spec.make = fail
raises(ZeroDivisionError, build, custom, spec)

trace = []


class Name(str):
    def __del__(self):
        trace.append("name")


class Rejected:
    def __del__(self):
        trace.append("candidate")


class Ordering:
    make = Rejected

    @property
    def name(self):
        return Name("rejected")


raises(SystemError, build, execution, Ordering())
assert trace == ["name", "candidate"]
