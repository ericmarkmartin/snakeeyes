"""Signed indices, reference transfer, and observable callback order."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
for name in ("list_get", "list_ref", "tuple_get", "tuple_ref", "sequence_get",
             "list_set", "list_insert", "sequence_set", "sequence_delete"):
    fn = getattr(lib, "client_" + name)
    args = [ctypes.py_object, ctypes.c_ssize_t]
    if name.endswith(("_set", "_insert")):
        args.append(ctypes.py_object)
    fn.argtypes = args
    fn.restype = ctypes.c_void_p if name.endswith(("_get", "_ref")) else ctypes.c_int

lib.client_list_exchange.argtypes = [ctypes.py_object, ctypes.c_ssize_t, ctypes.py_object]
lib.client_list_exchange.restype = ctypes.py_object

decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ctypes.c_void_p]
decref.restype = None


def bad_index(fn, *args):
    try:
        fn(*args)
    except IndexError:
        return
    raise AssertionError("invalid index succeeded")


value = object()
items = [value]
for fn, seq, owned in (
    (lib.client_list_get, items, False),
    (lib.client_list_ref, items, True),
    (lib.client_tuple_get, (value,), False),
    (lib.client_tuple_ref, (value,), True),
    (lib.client_sequence_get, items, True),
):
    before = sys.getrefcount(value)
    ptr = fn(seq, 0)
    assert ptr == id(value) and sys.getrefcount(value) == before + owned
    if owned:
        decref(ptr)
    assert sys.getrefcount(value) == before
    bad_index(fn, seq, 1)
    if fn is not lib.client_sequence_get:
        bad_index(fn, seq, -1)

before = sys.getrefcount(value)
for i in (-1, 1, -sys.maxsize - 1, sys.maxsize):
    bad_index(lib.client_list_set, items, i, value)
    assert items == [value] and sys.getrefcount(value) == before
assert lib.client_list_set(items, 0, value) == 0
assert sys.getrefcount(value) == before

events = []


class Old:
    def __del__(self):
        events.append(lib.client_list_get(items, 0) == id(value))
        items.append("finalized")


items = [Old()]
assert lib.client_list_set(items, 0, value) == 0
assert events == [True] and items == [value, "finalized"]
for pos in (-sys.maxsize - 1, -1, 0, 2, sys.maxsize):
    expected = list(items)
    expected.insert(pos, "inserted")
    assert lib.client_list_insert(items, pos, "inserted") == 0
    assert items == expected


class Sequence:
    def __len__(self):
        events.append("length")
        return 4

    def __getitem__(self, index):
        events.append(("get", index))
        return value

    def __setitem__(self, index, obj):
        events.append(("set", index, obj))

    def __delitem__(self, index):
        events.append(("delete", index))


seq = Sequence()
events.clear()
ptr = lib.client_sequence_get(seq, -5)
assert ptr == id(value)
decref(ptr)
assert lib.client_sequence_set(seq, -1, value) == 0
assert lib.client_sequence_delete(seq, 0) == 0
assert events == ["length", ("get", -1), "length", ("set", 3, value), ("delete", 0)]

failure = ValueError("length failed")


class Broken(Sequence):
    def __len__(self):
        raise failure


events.clear()
for fn, args in ((lib.client_sequence_get, ()), (lib.client_sequence_set, (value,)),
                 (lib.client_sequence_delete, ())):
    try:
        fn(Broken(), -1, *args)
    except ValueError as exc:
        assert exc is failure
    else:
        raise AssertionError("ignored failure during index adjustment")
assert not events


created = object()


class MutableLength:
    def __init__(self):
        self.items = [value]

    def __len__(self):
        self.items.append(created)
        return len(self.items)

    def __getitem__(self, index):
        assert index == 1 and len(self.items) == 2
        return self.items[index]


ptr = lib.client_sequence_get(MutableLength(), -1)
assert ptr == id(created)
decref(ptr)


class WithoutLength:
    def __delitem__(self, index):
        events.append(index)


assert lib.client_sequence_delete(WithoutLength(), -4) == 0
assert events == [-4]


class KeyEcho:
    def __getitem__(self, index):
        events.append(("read", index))
        return index

    def __setitem__(self, index, item):
        events.append(("set", index, item))
        return index

    def __delitem__(self, index):
        events.append(("delete", index))
        return index


class RebindWhileMeasuring(KeyEcho):
    def __len__(self):
        events.append("length")
        type(self).__getitem__ = KeyEcho.__getitem__
        return 4

    def __getitem__(self, index):
        raise AssertionError("captured the getter before adjusting the index")


events.clear()
echo = RebindWhileMeasuring()
ptr = lib.client_sequence_get(echo, -1004)
assert ctypes.cast(ptr, ctypes.py_object).value == -1000
decref(ptr)
assert lib.client_sequence_set(echo, -1004, echo) == 0
assert lib.client_sequence_delete(echo, -1004) == 0
assert events == [
    "length", ("read", -1000), "length", ("set", -1000, echo), "length", ("delete", -1000)
]


# The direct API rejects -1. The sequence protocol adjusts it once.
# Both promoted aliases must remain live after the tuple is gone.
import weakref


class TupleValue:
    pass


item = TupleValue()
watch = weakref.ref(item)
pair = (item, item)
bad_index(lib.client_tuple_ref, pair, -1)
bad_index(lib.client_sequence_get, pair, -3)
last = lib.client_sequence_get(pair, -1)
first = lib.client_sequence_get(pair, -2)
assert last == first == id(item)
del pair, item
assert watch() is not None
decref(last)
assert watch() is not None
decref(first)
assert watch() is None


class TupleOverride(tuple):
    def __len__(self):
        events.append("tuple length")
        return 7

    def __getitem__(self, index):
        events.append(("tuple get", index))
        return value


events.clear()
special = TupleOverride((object(),))
stored = tuple.__getitem__(special, 0)
assert lib.client_tuple_get(special, 0) == id(stored)
bad_index(lib.client_tuple_ref, special, -1)
assert events == []
ptr = lib.client_sequence_get(special, -1)
assert ptr == id(value)
decref(ptr)
assert events == ["tuple length", ("tuple get", 6)]


def check_list_exchange():
    exchange = lib.client_list_exchange

    old, new = object(), object()
    items = [old, old]
    held_old = sys.getrefcount(old)
    held_new = sys.getrefcount(new)
    result = exchange(items, 0, new)
    assert result is old and items == [new, old]
    assert sys.getrefcount(old) == held_old
    assert sys.getrefcount(new) == held_new + 1
    del result
    assert sys.getrefcount(old) == held_old - 1

    # The caller gets an additional reference when the two values coincide.
    same = exchange(items, 0, new)
    assert same is new and sys.getrefcount(new) == held_new + 2
    del same
    assert sys.getrefcount(new) == held_new + 1
    for index in (-1, 2, -sys.maxsize - 1, sys.maxsize):
        bad_index(exchange, items, index, new)
        assert items == [new, old] and sys.getrefcount(new) == held_new + 1

    original = exchange(items, 0, items)
    assert original is new and items[0] is items
    alias = exchange(items, 0, items)
    assert alias is items and items[0] is items
    items.clear()
    assert alias == []

    class Direct(list):
        def __getitem__(self, key):
            raise AssertionError("unexpected subscription")

        def __setitem__(self, key, value):
            raise AssertionError("unexpected assignment")

    events = []

    class Displaced:
        def __del__(self):
            events.append(list(target))

    target = Direct([Displaced()])
    kept = exchange(target, 0, new)
    assert target == [new] and not events
    del kept
    assert events == [[new]]


check_list_exchange()


def check_reentrant_assignment():
    """The displaced object's finalizer reads the already committed row."""
    target = []
    trace = []
    first, rest = object(), object()

    class Watch:
        def __del__(self):
            # Reenter through the generated C reader on the same list.
            item = lib.client_list_ref(target, 0)
            trace.append(item)
            target.append(ctypes.cast(item, ctypes.py_object).value)
            decref(item)

    target[:] = [Watch(), rest]
    assert lib.client_list_set(target, 0, first) == 0
    assert trace == [id(first)] and target == [first, rest, first]

    # The returned root defers exactly the same effect until its drop.
    trace.clear()
    target[:] = [Watch(), rest]
    held = lib.client_list_exchange(target, 0, first)
    assert not trace and target == [first, rest]
    del held
    assert trace == [id(first)] and target == [first, rest, first]

    # Another list slot also blocks finalization.
    trace.clear()
    target[:] = [Watch()] * 2
    assert lib.client_list_set(target, 0, first) == 0
    assert not trace
    assert lib.client_list_set(target, 1, rest) == 0
    assert trace == [id(first)] and target == [first, rest, first]


check_reentrant_assignment()


# Raw projection bypasses both overrides. Each successful read acquires
# one root, even if two different cells point at the same value.
class GuardedPair(tuple):
    def __len__(self):
        raise AssertionError("unexpected length dispatch")

    def __getitem__(self, index):
        raise AssertionError("unexpected item dispatch")


member = TupleValue()
watch_member = weakref.ref(member)
guarded_pair = GuardedPair((member, member, object(), IndexError()))
before = sys.getrefcount(member)
one = lib.client_tuple_ref(guarded_pair, 0)
bad_index(lib.client_tuple_ref, guarded_pair, 4)
assert sys.getrefcount(member) == before + 1
two = lib.client_tuple_ref(guarded_pair, 1)
assert one == two == id(member) and sys.getrefcount(member) == before + 2
del guarded_pair, member
assert watch_member() is not None
decref(one)
assert watch_member() is not None
decref(two)
assert watch_member() is None


# Signed adjustment calls the subclass before the item method. Its
# changes survive an invalid adjusted index and a length overflow.
def check_signed_dispatch():
    trace = []
    first = object()
    last = object()

    class Flip(list):
        def __len__(self):
            trace.append("length")
            self.reverse()
            return list.__len__(self)

        def __getitem__(self, index):
            trace.append(("get", index))
            if index < 0:
                raise IndexError
            return list.__getitem__(self, index)

        def __setitem__(self, index, obj):
            trace.append(("set", index))
            if index < 0:
                raise IndexError
            list.__setitem__(self, index, obj)

        def __delitem__(self, index):
            trace.append(("delete", index))
            if index < 0:
                raise IndexError
            list.__delitem__(self, index)

    target = Flip([first, first, last])
    before = sys.getrefcount(first)
    ptr = lib.client_sequence_get(target, -1)
    assert ptr == id(first) and target == [last, first, first]
    assert sys.getrefcount(first) == before + 1
    assert lib.client_sequence_set(target, -2, last) == 0
    assert target == [first, last, last]
    assert lib.client_sequence_delete(target, -3) == 0
    assert target == [last, first]
    assert trace == ["length", ("get", 2), "length", ("set", 1),
                     "length", ("delete", 0)]
    decref(ptr)
    assert sys.getrefcount(first) == before - 1

    trace.clear()
    before = sys.getrefcount(last)
    bad_index(lib.client_sequence_set, target, -3, last)
    assert trace == ["length", ("set", -1)]
    assert target == [first, last] and sys.getrefcount(last) == before

    class Overflow(Flip):
        def __len__(self):
            super().__len__()
            return sys.maxsize + 1

    trace.clear()
    target = Overflow([first, last])
    try:
        lib.client_sequence_delete(target, -1)
    except OverflowError:
        pass
    else:
        raise AssertionError("length overflow was ignored")
    assert trace == ["length"] and target == [last, first]

    class NoAssignment(tuple):
        def __len__(self):
            raise AssertionError("missing assignment slot should bypass length")

    immutable = NoAssignment((first, last))
    for fn, args in ((lib.client_sequence_set, (last,)), (lib.client_sequence_delete, ())):
        try:
            fn(immutable, -1, *args)
        except TypeError:
            pass
        else:
            raise AssertionError("tuple mutation succeeded")

    # The removed last owner observes the shifted list and can append.
    trace.clear()

    class Removed:
        def __del__(self):
            trace.append(tuple(target))
            target.append(first)

    target = [first, Removed(), last]
    assert lib.client_sequence_delete(target, -2) == 0
    assert trace == [(first, last)] and target == [first, last, first]
    assert lib.client_sequence_delete(target, -3) == 0
    assert target == [last, first]

    # Reading the middle item defers the same callback. The shifted
    # row has only two items, so both retries at -3 are rejected.
    trace.clear()
    target = [first, Removed(), last]
    held = lib.client_sequence_get(target, -2)
    assert lib.client_sequence_delete(target, -2) == 0
    assert not trace and target == [first, last]
    bad_index(lib.client_sequence_delete, target, -3)
    bad_index(lib.client_sequence_set, target, -3, ctypes.cast(held, ctypes.py_object).value)
    assert not trace and target == [first, last]
    decref(held)
    assert trace == [(first, last)] and target == [first, last, first]


check_signed_dispatch()
