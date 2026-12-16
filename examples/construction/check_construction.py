"""Test complete, incomplete, and refused list/tuple construction."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
lib.inspect_build.argtypes = [ctypes.c_int, ctypes.py_object, ctypes.py_object, ctypes.c_ssize_t]
lib.inspect_build.restype = ctypes.py_object
lib.inspect_shared.argtypes = [ctypes.py_object, ctypes.py_object]
lib.inspect_shared.restype = ctypes.c_int
lib.client_tuple_self.argtypes = [ctypes.py_object, ctypes.c_ssize_t]
lib.client_tuple_self.restype = ctypes.c_int


def fails(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError(f"expected {error}")


cancel = lib.client_tuple_cancel
cancel.argtypes = [ctypes.c_ssize_t]
cancel.restype = ctypes.c_int
# Cover the empty singleton, every cache size and a size outside it.
for size in range(22):
    assert cancel(size) == 0
    assert cancel(size) == 0
fails(SystemError, cancel, -1)
fails((MemoryError, OverflowError), cancel, sys.maxsize)

first, second = object(), object()
before = sys.getrefcount(first), sys.getrefcount(second)
for kind in (list, tuple):
    new = getattr(lib, f"client_{kind.__name__}_new")
    new.argtypes = [ctypes.c_ssize_t]
    new.restype = ctypes.py_object
    assert new(0) == kind()
    fails(SystemError, new, -1)
    fails((MemoryError, OverflowError), new, sys.maxsize)

    one = getattr(lib, f"client_{kind.__name__}_one")
    one.argtypes = [ctypes.py_object]
    one.restype = ctypes.py_object
    assert one(None) == kind([None])
    obj = one(first)
    assert type(obj) is kind and obj[0] is first and len(obj) == 1
    assert sys.getrefcount(first) == before[0] + 1
    del obj
    assert sys.getrefcount(first) == before[0]

    obj = lib.inspect_build(kind is tuple, first, second, 0)
    assert type(obj) is kind and obj[0] is first and obj[1] is second
    assert (sys.getrefcount(first), sys.getrefcount(second)) == (before[0] + 1, before[1] + 1)
    del obj
    for index in (-1, 2):
        fails(IndexError, lib.inspect_build, kind is tuple, first, second, index)
        assert (sys.getrefcount(first), sys.getrefcount(second)) == before

shared = (first,)
fails(SystemError, lib.inspect_shared, shared, second)
assert shared == (first,) and sys.getrefcount(second) == before[1]


# The incoming and displaced references may both denote the same item.
# Each initialized slot still contributes one independent strong reference.
for kind in (list, tuple):
    old = sys.getrefcount(first)
    both = lib.inspect_build(kind is tuple, first, first, 0)
    assert type(both) is kind and both[0] is both[1] is first
    assert sys.getrefcount(first) == old + 2
    del both
    assert sys.getrefcount(first) == old
    for invalid in (-sys.maxsize - 1, sys.maxsize):
        fails(IndexError, lib.inspect_build, kind is tuple, first, first, invalid)
        assert sys.getrefcount(first) == old

# The shared-tuple ownership check can precede index validation at size zero.
fails(SystemError, lib.inspect_shared, (), first)
assert sys.getrefcount(first) == old

# The incoming reference aliases the receiver and is consumed on failure.
# Even the endpoints of Py_ssize_t reach SystemError before IndexError.
for obj in ((), shared):
    baseline = sys.getrefcount(obj)
    for index in (-sys.maxsize - 1, -1, 0, 1, sys.maxsize):
        fails(SystemError, lib.client_tuple_self, obj, index)
        assert sys.getrefcount(obj) == baseline
assert shared == (first,)


# The destructor runs while the tuple remains private. It observes slot
# zero by borrowing the exact pointer that the replacement just stored.
def check_tuple_observer(build, value, *, immortal=False):
    seen = ctypes.c_void_p(1)
    initial = sys.getrefcount(value)
    result = build(value, ctypes.byref(seen))
    assert type(result) is tuple and len(result) == 1 and result[0] is value
    assert seen.value == id(value)
    if not immortal:
        assert sys.getrefcount(value) == initial + 1
    del result
    assert sys.getrefcount(value) == initial


# Compare the native GC inspection path with the generated builder.
for build in (lib.inspect_tuple_replace, lib.client_tuple_witness):
    build.argtypes = [ctypes.py_object, ctypes.POINTER(ctypes.c_void_p)]
    build.restype = ctypes.py_object
    for value in (object(), [], {"replacement": 5}):
        check_tuple_observer(build, value)
    # Immortal counts need not change when a new reference is acquired.
    for value in (None, True, 42):
        check_tuple_observer(build, value, immortal=True)

# An immediate success never transfers an exception to the output slot.
retry = lib.client_tuple_retry
retry.argtypes = [ctypes.py_object, ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_void_p)]
retry.restype = ctypes.py_object


def retry_once(value, seen):
    saved = ctypes.c_void_p()
    result = retry(value, seen, ctypes.byref(saved))
    assert saved.value is None
    return result


for value in (object(), [], {}, None, True, 42):
    check_tuple_observer(retry_once, value, immortal=value is None or type(value) in (bool, int))
