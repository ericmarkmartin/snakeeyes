"""CPython retrieves one item at a time and drops it before the next call."""
import ctypes as c
import sys


def bind(fn):
    fn.argtypes = (c.py_object, c.c_char_p, c.POINTER(c.c_int), c.POINTER(c.c_int))
    fn.restype = c.c_int
    return fn


def raises(exc, fn, *args):
    try:
        fn(*args)
    except exc as error:
        return error
    raise AssertionError(exc)


lib = c.PyDLL(sys.argv[1])
direct = bind(lib.client_group)
wrapped = bind(lib.client_tuple_group)
events = []
failure = ArithmeticError("pending")
left, right = c.c_int(), c.c_int()


class Item:
    def __init__(self, parent):
        self.parent = parent

    def __bool__(self):
        events.append("truth")
        return True

    def __del__(self):
        events.append("release")
        self.parent.second = [False]


class Parent:
    def __init__(self):
        self.second = [True]

    def __len__(self):
        events.append("length")
        return 2

    def __getitem__(self, i):
        events.append(("read", i))
        return Item(self) if i == 0 else self.second


class LengthError(Parent):
    def __len__(self):
        events.append("length failed")
        raise failure


class TruthError:
    def __bool__(self):
        events.append("truth failed")
        raise failure


class LookupErrorWithCleanup(Exception):
    def __del__(self):
        events.append("lookup error cleared")


class Child:
    def __len__(self):
        events.append("child length")
        return 1

    def __getitem__(self, i):
        events.append(("child read", i))
        raise LookupErrorWithCleanup("discard this error")

    def __del__(self):
        events.append("child released")


class LostChild(Parent):
    def __getitem__(self, i):
        return True if i == 0 else Child()


for parse, pack in [(direct, lambda x: x), (wrapped, lambda x: (x,))]:
    for obj, fmt in [
        ((0, 2), b"(pp)"),
        ([[], [1]], b"(pp):test"),
        ([[False], [True]], b"((p)(p))"),
        (((), 0, [(), 1]), b"(()p(()p))"),
        (bytearray([0, 1]), b"(pp)"),
    ]:
        left.value, right.value = -7, -8
        assert parse(pack(obj), fmt, left, right) == 1
        assert (left.value, right.value) == (0, 1)

    events.clear()
    # The first temporary's finalizer changes the second nested sequence.
    assert parse(pack(Parent()), b"(p(p))", left, right) == 1
    assert events == ["length", ("read", 0), "truth", "release", ("read", 1)]
    assert (left.value, right.value) == (1, 0)

    events.clear()
    left.value, right.value = 17, 18
    assert raises(ArithmeticError, parse, pack(LengthError()), b"(pp)", left, right) is failure
    assert events == ["length failed"]
    for bad in [None, 42, {0: 1, 1: 2}, b"ok", (), [1], [1, 2, 3]]:
        raises(TypeError, parse, pack(bad), b"(pp)", left, right)
    assert (left.value, right.value) == (17, 18)

    events.clear()
    assert raises(ArithmeticError, parse, pack([0, [TruthError()]]), b"(p(p))",
                  left, right) is failure
    assert events == ["truth failed"] and (left.value, right.value) == (0, 18)
    events.clear()
    err = raises(TypeError, parse, pack(LostChild()), b"(p(p))", left, right)
    assert "is not retrievable" in str(err)
    assert events == ["length", "child length", ("child read", 0), "lookup error cleared",
                      "child released"], events
    assert (left.value, right.value) == (1, 18)
    err = raises(TypeError, parse, pack((0, [1, 2])), b"(p(p));one item required",
                 left, right)
    assert str(err) == "one item required" and (left.value, right.value) == (0, 18)

events.clear()
left.value, right.value = 33, 44
for bad in [(), (Parent(), Parent())]:
    raises(TypeError, wrapped, bad, b"(pp)", left, right)
assert not events and (left.value, right.value) == (33, 44)
