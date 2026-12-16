import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
ptr, obj, text, size = c.c_void_p, c.py_object, c.c_char_p, c.c_ssize_t
out = c.POINTER(ptr)


def fn(name, result, *types):
    f = getattr(lib, name)
    f.argtypes, f.restype = types, result
    return f


def raises(exc, f, *args):
    try:
        f(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


single = fn("client_object", c.c_int, ptr, text, out)
one = fn("client_tuple", c.c_int, obj, text, out)
pair = fn("client_pair", c.c_int, obj, text, out, out)
pair_v = fn("inspect_pair", c.c_int, obj, text, out, out)
unpack = fn("client_unpack", c.c_int, obj, text, size, size, out, out)
hold = fn("client_hold", obj, obj, text)

x, y, untouched = object(), object(), object()
args = (x,)
a, b = ptr(id(untouched)), ptr(id(untouched))
assert single(id(args), b"O", a) == 1 and a.value == id(args)
assert one(args, b"O", a) == 1 and a.value == id(x)
raises(TypeError, single, None, b"O", a)
raises(SystemError, single, id(args), b"|O", a)
raises(SystemError, one, x, b"O", a)
assert a.value == id(x)
assert one((), b"|O", a) == 1 and a.value == id(x)

for parse in (pair, pair_v):
    a.value = b.value = id(untouched)
    raises(TypeError, parse, (), b"O|O:name", a, b)
    raises(TypeError, parse, (x, y, x), b"OO;bad arity", a, b)
    raises(SystemError, parse, [x, y], b"OO", a, b)
    assert a.value == b.value == id(untouched)
    assert parse((), b"|OO", a, b) == 1
    assert a.value == b.value == id(untouched)
    assert parse((x,), b"O|O", a, b) == 1
    assert a.value == id(x) and b.value == id(untouched)
    count = sys.getrefcount(x)
    assert parse((x, x), b"OO", a, b) == 1
    assert a.value == b.value == id(x) and sys.getrefcount(x) == count
    assert parse((None, y), b"OO", a, b) == 1
    assert a.value == id(None) and b.value == id(y)

a.value = b.value = id(untouched)
assert unpack((), None, 0, 2, a, b) == 1
assert a.value == b.value == id(untouched)
assert unpack(args, b"probe", 1, 2, a, b) == 1
assert a.value == id(x) and b.value == id(untouched)
raises(TypeError, unpack, args, None, 2, 2, a, b)
raises(SystemError, unpack, x, b"probe", 0, 2, a, b)
assert a.value == id(x) and b.value == id(untouched)
assert unpack((y, x), None, 0, 2, a, b) == 1
assert a.value == id(y) and b.value == id(x)


class Value:
    pass


held = hold((Value(),), b"O:only")
ref = weakref.ref(held)
gc.collect()
assert ref() is held
del held
gc.collect()
assert ref() is None
assert hold((None,), b"O") is None
raises(TypeError, hold, (), b"O")
raises(TypeError, hold, args + args, b"O")

# A typed pO! cursor points to one scalar cell and two type-check
# arguments. Truth conversion can change the actual type of a later input.
mixed = fn("inspect_mixed", c.c_int, obj, text, c.POINTER(c.c_int), obj, out)
flag, dest = c.c_int(23), ptr(42)


class Before:
    pass


class After:
    pass


class Retype:
    def __init__(self, target, cls):
        self.target = target
        self.cls = cls

    def __bool__(self):
        self.target.__class__ = self.cls
        if self.cls is Before:
            return False
        if self.cls is After:
            return True
        raise ValueError("after mutation")


class Third:
    pass


target = Before()
raises(TypeError, mixed, (Retype(target, After),), b"pO!", flag, After, dest)
assert type(target) is Before and flag.value == 23 and dest.value == 42
assert mixed((Retype(target, After), target), b"pO!", flag, After, dest) == 1
assert type(target) is After and flag.value == 1 and dest.value == id(target)
dest.value = 42
raises(TypeError, mixed, (Retype(target, Before), target), b"pO!", flag, After, dest)
assert type(target) is Before and flag.value == 0 and dest.value == 42
flag.value = 23
raises(ValueError, mixed, (Retype(target, Third), target), b"pO!", flag, Third, dest)
assert type(target) is Third and flag.value == 23 and dest.value == 42


# Direct argument unpacking uses tuple storage, even for a subclass
# with overridden Python sequence methods.
optional = fn("client_optional_or_self", obj, obj, text)


class TrapTuple(tuple):
    def __len__(self):
        raise AssertionError("direct tuple size required")

    def __getitem__(self, key):
        raise AssertionError("direct tuple element required")

    def __iter__(self):
        raise AssertionError("unexpected iteration")


def check_optional_retention():
    owner = TrapTuple()
    before = sys.getrefcount(owner)
    fallback = optional(owner, b"|O:optional")
    assert fallback is owner and sys.getrefcount(owner) == before + 1
    del fallback
    assert sys.getrefcount(owner) == before
    raises(TypeError, optional, owner, b"O:required")
    raises(SystemError, optional, [], b"|O")
    assert optional(TrapTuple((None,)), b"|O") is None

    item = Value()
    weak = weakref.ref(item)
    owner = TrapTuple((item,))
    before = sys.getrefcount(item)
    first = optional(owner, b"|O:O|O")
    second = hold(owner, b"O;OO")
    assert first is item and second is item
    assert sys.getrefcount(item) == before + 2
    del owner, item
    gc.collect()
    assert weak() is first
    del first
    assert weak() is second
    del second
    gc.collect()
    assert weak() is None


def check_direct_outputs():
    x, sentinel = Value(), object()
    one = TrapTuple((x,))
    repeated = TrapTuple((x, x))
    first, second = ptr(id(sentinel)), ptr(id(sentinel))
    count = sys.getrefcount(x)
    for parse in (pair, pair_v):
        first.value = second.value = id(sentinel)
        assert parse(one, b"O|O:OO|", first, second) == 1
        assert first.value == id(x) and second.value == id(sentinel)
        assert parse(repeated, b"OO;|O", first, second) == 1
        assert first.value == second.value == id(x)
    assert unpack(repeated, None, 1, 2, first, second) == 1
    assert first.value == second.value == id(x)
    # Reusing an old address in the omitted cell acquires no root.
    first.value = id(sentinel)
    assert unpack(one, None, 1, 2, first, second) == 1
    assert first.value == second.value == id(x)
    # The extra supplied output is also ignored with a smaller maximum.
    second.value = id(sentinel)
    assert unpack(one, None, 0, 1, first, second) == 1
    assert first.value == id(x) and second.value == id(sentinel)
    raises(TypeError, unpack, repeated, None, 0, 1, first, second)
    assert first.value == id(x) and second.value == id(sentinel)
    raises(TypeError, optional, repeated, b"|O")
    assert sys.getrefcount(x) == count


check_optional_retention()
check_direct_outputs()


def check_retired_borrows():
    item = Value()
    weak = weakref.ref(item)
    owner = TrapTuple((item, item))
    first, second = ptr(), ptr()
    assert pair_v(owner, b"OO", first, second) == 1
    address = id(item)
    assert first.value == second.value == address
    raw = bytes(first), bytes(second)
    del owner, item
    gc.collect()
    assert weak() is None
    # Inspect only the bytes of our two destination cells.
    assert (bytes(first), bytes(second)) == raw


check_retired_borrows()


build_hold = fn("client_build_and_hold", obj, text, obj, text)
move_hold = fn("inspect_build_transfer", obj, c.c_int, obj, text)


def check_build_hold():
    # A bare object format returns its input as the temporary. Grouping
    # introduces a new singleton whose sole item is that input.
    for build, bare, grouped in ((build_hold, b"O", b"(O)"),
                                 (build_hold, b" S ", b"( S )"),
                                 (move_hold, 0, 1)):
        item = Value()
        weak = weakref.ref(item)
        args = TrapTuple((item,))
        n_item, n_args = sys.getrefcount(item), sys.getrefcount(args)
        inner = build(bare, args, b"O:inner")
        outer = build(grouped, args, b"O;outer")
        assert inner is item and outer is args
        assert sys.getrefcount(item) == n_item + 1
        assert sys.getrefcount(args) == n_args + 1
        assert build(grouped, None, b"O") is None
        assert build(bare, (None,), b"O") is None
        for wrong, error in ((item, SystemError), (TrapTuple(), TypeError),
                             (TrapTuple((item, item)), TypeError)):
            before = sys.getrefcount(wrong)
            raises(error, build, bare, wrong, b"O:arity")
            assert sys.getrefcount(wrong) == before
        del wrong, item, args, outer
        gc.collect()
        assert weak() is inner
        del inner
        gc.collect()
        assert weak() is None


check_build_hold()


def check_build_pair_failure():
    inspect = fn("inspect_build_pair", obj, c.c_int, obj, text)
    move_pair = fn("inspect_move_fresh_pair", obj, obj)
    item = Value()
    before = sys.getrefcount(item)
    for flags in range(4):
        raises(TypeError, inspect, flags, item, b"|O:alias_pair")
        assert sys.getrefcount(item) == before

    seen = []

    def make():
        value = Value()
        seen.append(weakref.ref(value))
        return value

    # CPython also collects the now-unreferenced child. The parser's
    # diagnostic must remain intact across both transfer releases.
    try:
        move_pair(make)
    except TypeError as error:
        assert "made_pair" in str(error)
    else:
        raise AssertionError("a pair cannot satisfy |O")
    assert len(seen) == 1 and seen[0]() is None


check_build_pair_failure()


def check_read_and_drop():
    consume = fn("inspect_read_and_drop", c.c_int, obj, text, out, out)

    def run(count, fmt, success):
        sentinel = object()
        first, second = ptr(id(sentinel)), ptr(id(sentinel))
        original = bytes(first), bytes(second)
        snapshots = []

        def make():
            item = Value()
            snapshots.append((weakref.ref(item), bytes(ptr(id(item)))))
            return TrapTuple((item,) * count)

        if success:
            assert consume(make, fmt, first, second) == 1
        else:
            raises(TypeError, consume, make, fmt, first, second)
        assert len(snapshots) == 1
        weak, word = snapshots[0]
        assert weak() is None
        # Only copy the object representation of each destination.
        # An old byte sequence conveys no right to use it as a pointer.
        written = count if success else 0
        expected = (word,) * written + original[written:]
        assert (bytes(first), bytes(second)) == expected

    run(1, b"O|O", True)
    run(2, b"OO", True)
    run(1, b"OO", False)
    run(3, b"O|O", False)


check_read_and_drop()


def check_keep_first():
    keep = fn("inspect_keep_first", obj, obj, text, out, out)

    def run(count, fmt, success, distinct=False, linked=False):
        sentinel = object()
        first, second = ptr(id(sentinel)), ptr(id(sentinel))
        original = bytes(first), bytes(second)
        snapshots = []

        def make():
            x = Value()
            items = (x, Value()) if distinct else (x,) * count
            if linked:
                x.peer = items[1]
            snapshots.extend((weakref.ref(y), bytes(ptr(id(y)))) for y in items)
            return TrapTuple(items)

        if success:
            saved = keep(make, fmt, first, second)
            assert snapshots[0][0]() is saved
            if linked:
                assert snapshots[1][0]() is saved.peer
            elif distinct:
                assert snapshots[1][0]() is None
            assert sys.getrefcount(saved) == 2
            del saved
        else:
            raises(TypeError, keep, make, fmt, first, second)
        assert len(snapshots) == count
        assert all(ref() is None for ref, _ in snapshots)
        words = tuple(word for _, word in snapshots) if success else ()
        assert (bytes(first), bytes(second)) == words + original[len(words):]

    run(1, b"O|O", True)
    run(2, b"OO", True)
    run(2, b"OO", True, distinct=True)
    run(2, b"OO", True, distinct=True, linked=True)
    run(1, b"OO", False)
    run(3, b"O|O", False)


check_keep_first()


def check_optional_first():
    keep = fn("inspect_keep_first", obj, obj, text, out, out)
    self_default = fn("inspect_keep_self", obj, obj, text, out, out)

    # The tuple is the only incoming reference and also the default.
    observed = []

    def make_empty():
        owner = TrapTuple()
        observed.append(id(owner))
        return owner

    other = Value()
    first, second = ptr(), ptr(id(other))
    saved = self_default(make_empty, b"|OO", first, second)
    assert observed == [id(saved)] and first.value == id(saved)
    assert second.value == id(other) and sys.getrefcount(saved) == 2
    old_raw, weak = bytes(second), weakref.ref(other)
    del other
    assert weak() is None and bytes(second) == old_raw
    del saved

    # A separate live fallback also works and receives its own root.
    other = Value()
    first.value = second.value = id(other)
    before = sys.getrefcount(other)
    saved = keep(TrapTuple, b"|OO:default", first, second)
    assert saved is other and sys.getrefcount(other) == before + 1
    del saved
    assert sys.getrefcount(other) == before

    # With a nonempty input even an initially null first cell is safe.
    first.value = None
    saved = keep(lambda: TrapTuple((Value(),)), b"|OO", first, second)
    assert first.value == id(saved) and second.value == id(other)
    del saved

    # A failed parsing operation never consults a fallback.
    first.value = None
    raises(TypeError, keep, lambda: (1, 2, 3), b"|OO", first, second)
    assert first.value is None and second.value == id(other)


check_optional_first()


def check_installed_default():
    keep = fn("inspect_keep_self", obj, obj, text, out, out)
    first, second = ptr(), ptr(id(untouched))

    # A pair is exactly where the wider selector stops agreeing with
    # the one-output wrapper. Both outputs borrow the same value.
    def repeated():
        item = Value()
        return TrapTuple((item, item))

    raises(TypeError, optional, repeated(), b"|O")
    saved = keep(repeated, b"|OO", first, second)
    assert first.value == second.value == id(saved)
    assert sys.getrefcount(saved) == 2
    ref = weakref.ref(saved)
    del saved
    assert ref() is None

    # On rejection only the initial store has run. Obtain expected
    # byte sequences while the respective objects are still live.
    for wrong_type in (True, False):
        snapshots = []
        marker = Value()
        first.value = second.value = id(marker)
        before = bytes(second)

        def rejected():
            item = Value()
            owner = item if wrong_type else TrapTuple((item,) * 3)
            snapshots.append((weakref.ref(item), bytes(ptr(id(owner)))))
            return owner

        raises(SystemError if wrong_type else TypeError, keep, rejected, b"|OO", first, second)
        assert len(snapshots) == 1
        weak, owner_bytes = snapshots[0]
        assert weak() is None
        assert (bytes(first), bytes(second)) == (owner_bytes, before)


check_installed_default()


def check_nullable_output():
    # Avoid converting NULL to py_object. PyDLL propagates a pending
    # exception independently of how ctypes decodes the result word.
    keep = lib["inspect_keep_first"]
    keep.argtypes, keep.restype = (obj, text, out, out), ptr
    marker = Value()
    first, second = ptr(), ptr(id(marker))
    before = bytes(first), bytes(second)
    released = []

    class Tracked(TrapTuple):
        def __del__(self):
            released.append(True)

    assert keep(Tracked, b"|OO", first, second) is None
    assert (bytes(first), bytes(second)) == before and len(released) == 1
    raises(TypeError, keep, Tracked, b"O|O", first, second)
    assert (bytes(first), bytes(second)) == before and len(released) == 2

    # Supplying Python None overwrites the null fallback with the
    # non-null address of an actual object.
    keep_object = fn("inspect_keep_first", obj, obj, text, out, out)
    assert keep_object(lambda: (None,), b"|OO", first, second) is None
    assert first.value == id(None) and second.value == id(marker)


check_nullable_output()


def check_first_status():
    status = fn("inspect_first_status", c.c_int, obj, text, out, out, c.POINTER(c.c_int))

    def run(count, fmt, code, error=None):
        events = []
        snapshots = []
        first, second = ptr(), ptr(id(untouched))
        original = bytes(first), bytes(second)
        recorded = c.c_int(99)

        class Item:
            def __del__(self):
                events.append("item")

        class Input(TrapTuple):
            def __del__(self):
                events.append("input")

        def make():
            if count == 0:
                return Input()
            item = Item()
            snapshots.append((weakref.ref(item), bytes(ptr(id(item)))))
            if count is None:
                return item
            return Input((item,) * count)

        if error is None:
            assert status(make, fmt, first, second, recorded) == code
        else:
            raises(error, status, make, fmt, first, second, recorded)
        assert recorded.value == code
        expected = ["input"] if count is not None else []
        if count != 0:
            expected.append("item")
        assert events == expected
        assert all(ref() is None for ref, _ in snapshots)
        written = count if code == 1 else 0
        prefix = (snapshots[0][1],) * written if written else ()
        assert (bytes(first), bytes(second)) == prefix + original[written:]

    run(0, b"|OO", 0)
    run(0, b"O|O", -1, TypeError)
    run(1, b"|OO", 1)
    run(2, b"OO", 1)
    run(3, b"|OO", -1, TypeError)
    run(None, b"|OO", -1, SystemError)


check_first_status()
