"""Integer payloads, __index__ effects, and caller-owned overflow storage."""
import ctypes as c
import sys
import warnings

lib = c.PyDLL(sys.argv[1])
top = 2**63 - 1
maximum = 2**64 - 1


class Index:
    def __init__(self, n):
        self.n = n

    def __index__(self):
        return self.n


class Subclass(int):
    def __index__(self):
        raise AssertionError("should use the integer payload")


class Broken:
    def __index__(self):
        raise LookupError("index failed")


def expect(error, fn, *args):
    try:
        fn(*args)
    except error:
        return
    raise AssertionError((fn, args))


for name, ty in [("long", c.c_long), ("ll", c.c_longlong), ("ssize", c.c_ssize_t),
                 ("ulong", c.c_ulong), ("ull", c.c_ulonglong), ("size", c.c_size_t)]:
    fn = getattr(lib, "client_from_" + name)
    fn.argtypes = [ty]
    fn.restype = c.py_object
    for n in ([-top-1, -1, 0, top] if ty(-1).value < 0 else [0, top, maximum]):
        result = fn(n)
        assert type(result) is int and result == n

lib.client_from_bool.argtypes = [c.c_long]
lib.client_from_bool.restype = c.py_object
for n in [-top-1, -1, 0, 1, top]:
    assert lib.client_from_bool(n) is bool(n)

for name, ty in [("int", c.c_int), ("long", c.c_long), ("ll", c.c_longlong)]:
    fn = getattr(lib, "client_as_" + name)
    fn.argtypes = [c.py_object]
    fn.restype = ty
    bound = 2**(8*c.sizeof(ty)-1)
    for n in [-bound, -1, 0, bound-1]:
        assert fn(Index(n)) == fn(Subclass(n)) == n
    expect(LookupError, fn, Broken())
    for n in [-bound-1, bound, 2**130]:
        expect(OverflowError, fn, Index(n))

for fn in [lib.client_as_ulong, lib.client_as_ull, lib.client_as_size]:
    fn.argtypes = [c.py_object]
    fn.restype = c.c_uint64
    assert fn(Subclass(maximum)) == maximum
    expect(TypeError, fn, Broken())
    expect(OverflowError, fn, -1)
    expect(OverflowError, fn, maximum+1)

for fn in [lib.client_ulong_mask, lib.client_ull_mask]:
    fn.argtypes = [c.py_object]
    fn.restype = c.c_uint64
    for n in [-(2**200)+7, -1, 0, maximum, 2**140+3]:
        assert fn(Index(n)) == fn(Subclass(n)) == n & maximum
    expect(LookupError, fn, Broken())

for fn in [lib.client_long_overflow, lib.client_ll_overflow]:
    fn.argtypes = [c.py_object, c.POINTER(c.c_int)]
    fn.restype = c.c_int64
    for n, sign in [(-top-2, -1), (-top-1, 0), (-1, 0), (top, 0), (top+1, 1)]:
        flag = c.c_int(42)
        assert fn(Index(n), c.byref(flag)) == (-1 if sign else n)
        assert flag.value == sign
    flag = c.c_int(42)
    expect(LookupError, fn, Broken(), c.byref(flag))
    assert flag.value == 0


direction = lib.client_overflow_direction
direction.argtypes = [c.py_object]
direction.restype = c.c_int
for n, sign in [(-top-2, -1), (-top-1, 0), (-1, 0), (top, 0), (top+1, 1)]:
    assert direction(Index(n)) == direction(Subclass(n)) == sign
expect(LookupError, direction, Broken())

# A short-lived integer subclass lets us observe the order between
# releasing __index__'s result and installing OverflowError.

lib.inspect_integer_type.argtypes = []
lib.inspect_integer_type.restype = c.py_object
lib.inspect_finalized.argtypes = []
lib.inspect_finalized.restype = c.c_int
ObservedInt = lib.inspect_integer_type()


class ObservedIndex(Index):
    def __index__(self):
        return ObservedInt(self.n)


with warnings.catch_warnings():
    warnings.simplefilter("ignore", DeprecationWarning)
    for fn, expected in [(lib.client_as_int, 1), (lib.client_as_long, 1), (lib.client_as_ll, 2)]:
        for n in [-1, 0, 3]:
            assert fn(ObservedIndex(n)) == n
            assert lib.inspect_finalized() == 1
        for n in [-2**90, 2**90]:
            expect(OverflowError, fn, ObservedIndex(n))
            observed = lib.inspect_finalized()
            assert observed == expected, (fn, n, observed)

        # Passing the integer itself does not borrow a new temporary.
        value = ObservedInt(2**90)
        expect(OverflowError, fn, value)
        assert lib.inspect_finalized() == 0
        del value
        assert lib.inspect_finalized() == 1

    # Turning the subclass warning into an error preempts conversion.
    # Both APIs now release the temporary with an exception pending.
    warnings.simplefilter("error", DeprecationWarning)
    for fn in [lib.client_as_int, lib.client_as_long, lib.client_as_ll]:
        expect(DeprecationWarning, fn, ObservedIndex(2**90))
        assert lib.inspect_finalized() == 2


# Both callbacks have a deliberate alias of the same ctypes int passed
# to the C client. The read and write order is specific to this runtime.
def aliased_output(fn, n, during=None, final=None, promote=False):
    cell = c.c_int(42)
    events = []

    class Temporary(int):
        def __del__(self):
            events.append(("release", cell.value))
            if final is not None:
                cell.value = final(cell.value)

    class Receiver:
        def __index__(self):
            events.append(("index", cell.value))
            if during is not None:
                cell.value = during
            if n is None:
                raise LookupError
            return Temporary(n)

    with warnings.catch_warnings():
        warnings.simplefilter("error" if promote else "ignore", DeprecationWarning)
        if n is None or promote:
            expect(LookupError if n is None else DeprecationWarning,
                   fn, Receiver(), c.byref(cell))
            result = None
        else:
            result = fn(Receiver(), c.byref(cell))
    return result, events, cell.value


def overwrite(_):
    return 23


def record(seen):
    return 20 + seen


for fn in [lib.client_long_overflow, lib.client_ll_overflow]:
    assert aliased_output(fn, None, 17) == (None, [("index", 0)], 17)
    for n, value, sign in [(-1, -1, 0), (-top - 1, -top - 1, 0), (top, top, 0),
                           (-2**90, -1, -1), (2**90, -1, 1)]:
        assert aliased_output(fn, n) == (value, [("index", 0), ("release", sign)], sign)
        seen = sign or 17
        trace = [("index", 0), ("release", seen)]
        assert aliased_output(fn, n, 17) == (value, trace, seen)
        assert aliased_output(fn, n, 17, overwrite) == (value, trace, 23)
        assert aliased_output(fn, n, 17, record) == (value, trace, 20 + seen)
    # A rejected temporary is released inside index validation. No
    # direction write takes place, even for an oversized integer.
    assert aliased_output(fn, 2**90, 17, overwrite, promote=True) == (
        None, [("index", 0), ("release", 17)], 23)
    assert aliased_output(fn, 2**90, 17, record, promote=True) == (
        None, [("index", 0), ("release", 17)], 37)
