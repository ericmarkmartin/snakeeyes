"""Separate the pending indicator, active handler and caller-owned triples."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for fn in (lib.inspect_handler, lib.inspect_roundtrip):
    fn.argtypes = [c.py_object]
    fn.restype = c.c_int
for fn in (lib.client_get_info, lib.client_normalize):
    fn.argtypes = [c.POINTER(c.c_void_p)] * 3
    fn.restype = None
lib.inspect_inherited.argtypes = []
lib.inspect_inherited.restype = c.c_int
decref = c.pythonapi.Py_DecRef
decref.argtypes = [c.c_void_p]
decref.restype = None
incref = c.pythonapi.Py_IncRef
incref.argtypes = [c.c_void_p]
incref.restype = None


def info():
    slots = [c.c_void_p() for _ in range(3)]
    lib.client_get_info(*slots)
    try:
        return tuple(slot.value for slot in slots)
    finally:
        for slot in slots:
            decref(slot)


def normalize(*args):
    slots = [c.c_void_p(id(obj)) if obj is not None else c.c_void_p() for obj in args]
    for slot in slots:
        incref(slot)
    lib.client_normalize(*slots)
    try:
        return tuple(c.cast(slot, c.py_object).value if slot.value else None for slot in slots)
    finally:
        for slot in slots:
            decref(slot)


def inherited():
    yield lib.inspect_inherited()


replacement = ValueError("replacement")
before = sys.getrefcount(replacement)
assert info() == (id(None), None, id(None))
assert lib.inspect_handler(replacement) == 1
assert lib.inspect_roundtrip(None) == 1
assert lib.inspect_roundtrip(replacement) == 1
assert sys.getrefcount(replacement) == before
assert normalize(None, None, None) == (None, None, None)
typ, exc, tb = normalize(ValueError, (1, 2), None)
assert typ is ValueError and exc.args == (1, 2) and tb is None

try:
    raise KeyError("active")
except KeyError as active:
    # The generator has an empty local exception slot. Clearing it
    # leaves the enclosing handler visible to the second API call.
    assert next(inherited()) == 1 and sys.exception() is active
    trace = active.__traceback__
    assert info() == (id(KeyError), id(active), id(trace))
    assert lib.inspect_handler(replacement) == 1
    assert lib.inspect_roundtrip(active) == 1
    assert lib.inspect_roundtrip(replacement) == 1
    assert active.__traceback__ is trace and sys.exception() is active
    assert normalize(LookupError, active, trace) == (KeyError, active, trace)
    typ, exc, tb = normalize(ValueError, "message", trace)
    assert tb is trace and exc.__traceback__ is None
assert sys.getrefcount(replacement) == before

failure = RuntimeError("normalization failed")


class Broken(Exception):
    def __init__(self):
        raise failure


typ, exc, tb = normalize(Broken, None, None)
assert typ is RuntimeError and exc is failure and tb is failure.__traceback__
