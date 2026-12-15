"""Per-interpreter attachment, reentrant releases and fatal preconditions."""

import ctypes as c
import os
import resource
import signal
import subprocess
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
ptr = c.c_void_p
obj = c.py_object


def bind(name, result, *args):
    function = getattr(lib, name)
    function.argtypes = args
    function.restype = result
    return function


definition = bind("inspect_definition", ptr, c.c_int)
create = bind("inspect_create", obj)
initialize = bind("inspect_initialize", ptr, ptr)
saved = bind("inspect_saved", obj, ptr, obj, c.POINTER(ptr))
add = bind("client_add", c.c_int, obj, ptr)
remove = bind("client_remove", c.c_int, ptr)
find = bind("client_find", ptr, ptr)
retain = bind("client_retain", obj, ptr)
drop = c.pythonapi.Py_DecRef
drop.argtypes = (ptr,)
drop.restype = None
legacy, multi, unused = map(definition, range(3))

if len(sys.argv) == 3:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    which = sys.argv[2]
    module = create()
    if which == "duplicate":
        assert add(module, legacy) == 0
        add(module, legacy)
    elif which == "null":
        add(module, None)
    elif which == "zero":
        remove(unused)
    elif which == "range":
        assert add(module, legacy) == 0 and initialize(unused)
        remove(unused)
    raise AssertionError("expected a fatal error")

assert find(legacy) is find(unused) is find(multi) is None
assert initialize(multi) == multi
first, second, third = create(), create(), create()
assert find(legacy) is None
for fn, args in [(add, (first, multi)), (remove, (multi,))]:
    try:
        fn(*args)
    except SystemError as exc:
        assert "module with slots" in str(exc)
    else:
        raise AssertionError("the empty slot array must still count")
assert find(multi) is None

exc = RuntimeError("saved")
slot = ptr()
assert saved(legacy, exc, c.byref(slot)) is exc and slot.value is None
count = sys.getrefcount(first)
assert add(first, legacy) == 0
assert sys.getrefcount(first) == count + 1
assert find(legacy) == id(first) and retain(legacy) is first
assert sys.getrefcount(first) == count + 1
assert saved(legacy, exc, c.byref(slot)) is exc and slot.value == id(first)
drop(slot)
assert remove(legacy) == 0 and find(legacy) is None
assert sys.getrefcount(first) == count
# A cleared cell still belongs to the allocated table.
assert remove(legacy) == 0

events = []


def displaced(_):
    events.append(find(legacy))
    events.append(add(third, legacy))


guard = weakref.ref(first, displaced)
assert add(first, legacy) == 0
del first
assert guard() is not None
assert add(second, legacy) == 0
assert guard() is None and events == [id(second), 0]
assert retain(legacy) is third
assert remove(legacy) == 0

# Removal also clears the cell before running a finalizer.
def cleared(_):
    events.append(find(legacy))
    events.append(add(second, legacy))


guard = weakref.ref(third, cleared)
assert add(third, legacy) == 0
del third
assert remove(legacy) == 0
assert guard() is None and events[-2:] == [None, 0]
assert find(legacy) == id(second)
assert remove(legacy) == 0

for name, marker in [
    ("duplicate", b"already added"),
    ("null", b"module definition is NULL"),
    ("zero", b"invalid module index"),
    ("range", b"Module index out of bounds"),
]:
    child = subprocess.run([sys.executable, __file__, os.path.abspath(sys.argv[1]), name],
                           capture_output=True, timeout=10)
    assert child.returncode == -signal.SIGABRT, (name, child.stderr)
    assert marker in child.stderr, (name, child.stderr)
