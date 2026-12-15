"""Strong acquisitions across deallocation and reentrant weakref callbacks."""
import ctypes as c
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
lib.make_target_type.argtypes = []
lib.make_target_type.restype = c.py_object
Target = lib.make_target_type()
decref = c.pythonapi.Py_DecRef
decref.argtypes = [c.c_void_p]
decref.restype = None
for create in (lib.client_weakref, lib.client_proxy):
    create.argtypes = [c.py_object, c.py_object]
    create.restype = c.py_object
for get in (lib.client_lock, lib.client_borrow):
    get.argtypes = [c.py_object]
    get.restype = c.c_void_p
lib.client_get_ref.argtypes = [c.py_object, c.POINTER(c.c_void_p)]
lib.client_get_ref.restype = c.c_int


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls:
        return
    raise AssertionError(f"expected {cls.__name__}")


# Wrap the proxy explicitly. ctypes otherwise probes attributes on the
# referent even after it has died.
for create in (lib.client_weakref, lib.client_proxy):
    fails(TypeError, create, 42, None)
    obj = Target()
    addr = id(obj)
    initial = sys.getrefcount(obj)
    ref = create(obj, c.py_object())
    assert create(obj, None) is ref  # reuse of a callback-free reference in CPython
    assert lib.client_borrow(c.py_object(ref)) == addr
    assert sys.getrefcount(obj) == initial
    slot = c.c_void_p()
    assert lib.client_get_ref(c.py_object(ref), slot) == 1 and slot.value == addr
    assert sys.getrefcount(obj) == initial + 1
    decref(slot)
    strong = lib.client_lock(c.py_object(ref))
    assert strong == addr
    del obj
    assert lib.client_borrow(c.py_object(ref)) == addr
    decref(strong)
    assert lib.client_get_ref(c.py_object(ref), slot) == 0 and slot.value is None
    assert lib.client_lock(c.py_object(ref)) is None
    assert lib.client_borrow(c.py_object(ref)) == id(None)

fails(TypeError, lib.client_lock, object())
fails(SystemError, lib.client_borrow, object())

events = []
failure = RuntimeError("weakref callback failed")


def observe(ref):
    events.append(("dead", lib.client_lock(c.py_object(ref)), lib.client_lock(other)))


def broken(ref):
    events.append(("broken", lib.client_lock(c.py_object(ref)), lib.client_lock(other)))
    raise failure


def report(event):
    events.append(("reported", event.exc_value is failure, event.object is broken))


saved = sys.unraisablehook
sys.unraisablehook = report
try:
    obj = Target()
    other = weakref.ref(obj)
    ref = lib.client_weakref(obj, observe)
    proxy = lib.client_proxy(obj, broken)
    del obj
finally:
    sys.unraisablehook = saved

assert events == [("broken", None, None), ("reported", True, True), ("dead", None, None)]
assert ref() is None and other() is None
fails(ReferenceError, str, proxy)


# A callback-free reference can be fresh or shared with an existing
# observer. Each successful round trip must return exactly one root.
roundtrip = lib.client_weak_roundtrip
roundtrip.argtypes = [c.py_object]
roundtrip.restype = c.c_void_p
fails(TypeError, roundtrip, 0)
for reuse in (False, True):
    obj = Target()
    watch = weakref.ref(obj) if reuse else None
    count = sys.getrefcount(obj)
    refs = weakref.getweakrefcount(obj)
    handle = roundtrip(obj)
    assert handle == id(obj) and sys.getrefcount(obj) == count + 1
    assert weakref.getweakrefcount(obj) == refs
    if watch is None:
        watch = weakref.ref(obj)
    del obj
    assert id(watch()) == handle
    decref(handle)
    assert watch() is None
