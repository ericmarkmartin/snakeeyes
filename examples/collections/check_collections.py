"""Storage projections, method dispatch, iteration and reentrant clear."""
import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
for name in ("dict_keys", "dict_values", "dict_items", "dict_copy", "dict_clear", "clear_keys",
             "mapping_keys", "mapping_values", "mapping_items", "dict_new",
             "list_tuple", "sequence_tuple", "sequence_list", "remaining_list"):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [] if name == "dict_new" else [c.py_object]
    fn.restype = None if name == "dict_clear" else c.py_object


class Custom(dict):
    def keys(self):
        return iter(["override"])

    def items(self):
        return ["anything"]

    def values(self):
        return 42


d = Custom(b=2, a=1)
assert lib.client_dict_keys(d) == ["b", "a"]
assert lib.client_dict_values(d) == [2, 1]
assert lib.client_dict_items(d) == [("b", 2), ("a", 1)]
assert lib.client_mapping_keys(d) == ["override"]
assert lib.client_mapping_items(d) == ["anything"]
try:
    lib.client_mapping_values(d)
except TypeError:
    pass
else:
    raise AssertionError("non-iterable method result accepted")

d = lib.client_dict_new()
assert d == {}
d["child"] = object()
copy = lib.client_dict_copy(d)
assert copy is not d and copy["child"] is d["child"]
for projection in ("keys", "values", "items"):
    assert getattr(lib, "client_mapping_" + projection)(d) == list(getattr(d, projection)())


class Refill:
    def __del__(self):
        d["observed"] = list(d)


d["victim"] = Refill()
lib.client_dict_clear(d)
assert d == {"observed": []}


d["victim"] = Refill()
assert lib.client_clear_keys(d) == ["observed"]
assert d == {"observed": []}
assert lib.client_clear_keys(d) == []
d = Custom(x=1)
assert lib.client_clear_keys(d) == ["override"] and not d
failure = LookupError("keys")


class RejectKeys(dict):
    def keys(self):
        assert not self
        self["from-callback"] = 1
        raise failure


d = RejectKeys(x=1)
try:
    lib.client_clear_keys(d)
except LookupError as error:
    assert error is failure and d == {"from-callback": 1}
else:
    raise AssertionError("lost the keys callback error")


class CustomList(list):
    def __iter__(self):
        return iter([9])


xs = CustomList([3, 4])
assert lib.client_list_tuple(xs) == (3, 4)
assert lib.client_sequence_tuple(xs) == (9,)
assert lib.client_sequence_list(xs) == [9]
pair = (object(), object())
count = sys.getrefcount(pair)
same = lib.client_sequence_tuple(pair)
assert same is pair and sys.getrefcount(pair) == count + 1
del same
assert sys.getrefcount(pair) == count
assert lib.client_sequence_list(iter(pair)) == list(pair)

for fn, cls in [(lib.client_set_new, set), (lib.client_frozen_new, frozenset)]:
    fn.argtypes = [c.c_void_p]
    fn.restype = c.py_object
    empty = fn(None)
    assert type(empty) is cls and not empty
    source = iter([1, 2, 2, 3])
    result = fn(id(source))
    assert type(result) is cls and result == {1, 2, 3}
    try:
        fn(id(None))
    except TypeError:
        pass
    else:
        raise AssertionError("Python None confused with a null pointer")



class RejectHash:
    def __hash__(self):
        raise hash_failure


class LastReference:
    def __del__(self):
        observed.append("released")


for measure in (lib.client_set_new_size, lib.client_frozen_new_size):
    measure.argtypes = [c.c_void_p]
    measure.restype = c.c_ssize_t
    assert measure(None) == 0
    try:
        measure(id(None))
    except TypeError:
        pass
    else:
        raise AssertionError("Python None confused with a null pointer")

    key = object()
    source = (key, key, 2, 3)
    before = sys.getrefcount(key)
    assert measure(id(source)) == 3
    assert sys.getrefcount(key) == before

    observed = []
    source = (LastReference() for _ in range(3))
    assert measure(id(source)) == 3
    assert observed == ["released"] * 3

    hash_failure = ValueError("hash failed during construction")
    source = (LastReference(), RejectHash())
    observed.clear()
    try:
        measure(id(source))
    except ValueError as error:
        assert error is hash_failure
    else:
        raise AssertionError("lost the constructor error")
    del source
    assert observed == ["released"]



class Collision:
    def __hash__(self):
        hashed.append(id(self))
        return 0


class TupleOverride(tuple):
    def __iter__(self):
        return iter([self[0], self[0]])


def check_tuple_source(make, measure):
    keys = {key: Collision() for key in (4, 6, 7, 8, 9)}
    source = tuple(keys[key] for key in (4, 6, 7, 4, 6, 8, 9, 4))
    expected = [id(key) for key in source]
    before = [sys.getrefcount(key) for key in keys.values()]
    hashed.clear()
    result = make(id(source))
    assert hashed == expected
    assert {id(key) for key in result} == set(expected)
    assert [sys.getrefcount(key) for key in keys.values()] == [n + 1 for n in before]
    del result
    hashed.clear()
    assert measure(id(source)) == 5
    assert hashed == expected
    assert [sys.getrefcount(key) for key in keys.values()] == before

    # The direct tuple rules require the built-in iteration behavior.
    override = TupleOverride(source)
    hashed.clear()
    assert measure(id(override)) == 1
    assert hashed == expected[:1] * 2


hashed = []
check_tuple_source(lib.client_set_new, lib.client_set_new_size)
check_tuple_source(lib.client_frozen_new, lib.client_frozen_new_size)



def check_temporary_membership(check):
    check.argtypes = [c.c_void_p, c.py_object]
    check.restype = c.c_int
    key = Collision()
    source = (key, key, Collision())
    before = sys.getrefcount(key)
    assert check(id(source), key) == 1
    assert check(id(source), source) == 0
    assert check(id(source), Collision()) == 0
    assert check(None, key) == 0
    assert sys.getrefcount(key) == before

    events = []
    failure = LookupError("membership hash")

    class TemporaryKey:
        def __del__(self):
            # Reenter the extension while the outer lookup's error is pending.
            events.append(("released", check(None, 0)))

    class RejectProbe:
        def __hash__(self):
            events.append("probe")
            raise failure

    source = (TemporaryKey() for _ in range(1))
    try:
        check(id(source), RejectProbe())
    except LookupError as error:
        assert error is failure
    else:
        raise AssertionError("lost the membership exception")
    assert events == ["probe", ("released", 0)]

    events.clear()
    rejected = ValueError("iteration")

    def bad_source():
        yield TemporaryKey()
        raise rejected

    source = bad_source()
    try:
        check(id(source), RejectProbe())
    except ValueError as error:
        assert error is rejected
    else:
        raise AssertionError("continued after failed set construction")
    assert events == [("released", 0)]


check_temporary_membership(lib.client_set_new_contains)
check_temporary_membership(lib.client_frozen_new_contains)


def check_mutating_comparison(mode, expected, trace):
    # CPython tracks sets. A resident can recover a new temporary through
    # the graph even if its caller has not yet received the new reference.
    events = []
    failure = LookupError("comparison callback")

    class Query:
        def __hash__(self):
            events.append("hash")
            return 2

    class Resident:
        def __hash__(self):
            return 2

        def __eq__(self, other):
            events.append("equal")
            if events.count("equal") > 1 or mode == "unchanged":
                return True
            owners = [value for value in gc.get_referrers(self)
                      if type(value) is set and len(value) == 1
                      and next(iter(value)) is self]
            assert len(owners) == 1
            owner = owners[0]
            if mode == "resize":
                for value in range(20, 25):
                    owner.add(value)
                for value in range(20, 25):
                    owner.remove(value)
            else:
                owner.remove(self)
                if mode == "reinsert":
                    self.owner = owner
                    self.replacement = other
                if mode == "raise":
                    raise failure
            return True

        def __del__(self):
            if hasattr(self, "replacement"):
                events.append("release")
                self.owner.add(self.replacement)

    source = (Resident() for _ in range(1))
    try:
        result = lib.client_set_new_contains(id(source), Query())
    except LookupError as error:
        assert mode == "raise" and error is failure
    else:
        assert mode != "raise" and result == expected
    assert events == trace


check_mutating_comparison("unchanged", 1, ["hash", "equal"])
check_mutating_comparison("remove", 0, ["hash", "equal"])
check_mutating_comparison("resize", 1, ["hash", "equal", "equal"])
check_mutating_comparison("reinsert", 1, ["hash", "equal", "release", "hash"])
check_mutating_comparison("raise", None, ["hash", "equal"])


def check_iterable_construction(make, cls, phase):
    events = []
    failure = LookupError(phase)

    class Terminal(StopIteration):
        def __del__(self):
            events.append("stop released")

    class Resident:
        def __hash__(self):
            events.append("insert")
            return 1

        def __del__(self):
            events.append("resident released")

    class Reject:
        def __hash__(self):
            events.append("reject")
            del self  # Keep the exception traceback from retaining the key.
            raise failure

        def __del__(self):
            events.append("key released")

    class Stream:
        resident = None

        def __iter__(self):
            return self

        def __next__(self):
            if self.resident is None:
                events.append("yield")
                item = Resident()
                self.resident = weakref.ref(item)
                return item
            # CPython 3.13.15 leaves the set untracked while it is filling.
            item = self.resident()
            assert item is not None
            assert all(type(owner) is not cls for owner in gc.get_referrers(item))
            del item, self
            if phase == "next":
                events.append("next failed")
                raise failure
            if phase == "store":
                events.append("yield rejected key")
                return Reject()
            events.append("end")
            raise Terminal()

        def __del__(self):
            events.append("iterator released")

    class Source:
        def __iter__(self):
            events.append("open")
            if phase == "open":
                raise failure
            return Stream()

    source = Source()
    try:
        result = make(id(source))
    except LookupError as error:
        assert phase != "stop" and error is failure
    else:
        assert phase == "stop"
        assert type(result) is cls and len(result) == 1 and gc.is_tracked(result)
        assert events[-1] == "iterator released"
        del result

    expected = ["open"]
    if phase != "open":
        expected += ["yield", "insert"]
        if phase == "next":
            expected += ["next failed"]
        elif phase == "store":
            expected += ["yield rejected key", "reject"]
        else:
            expected += ["end", "stop released"]
        expected += ["iterator released"]
        if phase == "store":
            expected += ["key released"]
        expected += ["resident released"]
    assert events == expected, (phase, events)


class SetSource(set):
    def __iter__(self):
        raise AssertionError("set storage bypassed")


class DictSource(dict):
    def __iter__(self):
        return iter(["override"])


class UnreachableProbe:
    def __hash__(self):
        raise AssertionError("consulted query after constructor failure")


for make, cls, measure, check in [
        (lib.client_set_new, set, lib.client_set_new_size, lib.client_set_new_contains),
        (lib.client_frozen_new, frozenset, lib.client_frozen_new_size, lib.client_frozen_new_contains),
]:
    for phase in ("open", "next", "store"):
        check_iterable_construction(measure, cls, phase)
        check_iterable_construction(lambda src: check(src, UnreachableProbe()), cls, phase)
    for phase in ("open", "next", "store", "stop"):
        check_iterable_construction(make, cls, phase)
    storage = SetSource([1, 2])
    mapping = DictSource(a=1)
    assert make(id(storage)) == {1, 2}
    assert make(id(mapping)) == {"override"}



def check_cached_sources(make, cls, measure):
    # Collisions require no comparisons when copying an existing set.
    armed = False
    events = []
    failure = LookupError("unexpected comparison")

    class Cached:
        def __init__(self, code):
            self.code = code

        def __hash__(self):
            if armed:
                raise AssertionError("rehashed a stored key")
            return self.code

        def __eq__(self, other):
            if armed:
                events.append((self, other))
                raise failure
            return False

    class FrozenSource(frozenset):
        def __iter__(self):
            raise AssertionError("read a frozen set through __iter__")

    keys = [Cached(37) for _ in range(9)]
    direct = SetSource(keys[:3])
    holes = SetSource(keys)
    holes.remove(keys[1])
    holes.remove(keys[5])
    frozen = FrozenSource(keys)
    stored = {key: value for value, key in enumerate(keys[:2])}
    distinct = [Cached(i) for i in range(12)]
    mapping = {key: object() for key in distinct}
    del mapping[distinct[3]], mapping[distinct[8]]

    armed = True
    for src, live in [
        (direct, keys[:3]),
        (holes, [key for i, key in enumerate(keys) if i not in (1, 5)]),
        (frozen, keys),
        (mapping, list(mapping)),
    ]:
        before = [sys.getrefcount(key) for key in live]
        result = make(id(src))
        assert type(result) is cls and result is not src
        assert {id(key) for key in result} == {id(key) for key in live}
        assert [sys.getrefcount(key) for key in live] == [n + 1 for n in before]
        del result
        assert measure(id(src)) == len(live)
        assert [sys.getrefcount(key) for key in live] == before
        assert not events

    # The exact-dictionary shortcut transfers cached hashes but still
    # compares colliding keys. This lies outside the collision-free case.
    try:
        make(id(stored))
    except LookupError as error:
        assert error is failure and len(events) == 1
        resident, candidate = events[0]
        assert resident is keys[0] and candidate is keys[1]
    else:
        raise AssertionError("lost exact-dictionary comparison failure")


check_cached_sources(lib.client_set_new, set, lib.client_set_new_size)
check_cached_sources(lib.client_frozen_new, frozenset, lib.client_frozen_new_size)



def check_cache_query(check, cls, kind, mode):
    # A changed hash can defeat the identity shortcut. Only the query
    # invokes the key, including when the source is an exact dictionary.
    events = []
    armed = False

    class Key(LookupError):
        def __hash__(self):
            if not armed:
                return 7
            events.append("hash")
            if mode in ("clear", "fail") and cls is set:
                [owner] = [ref for ref in gc.get_referrers(self)
                           if type(ref) is set and ref is not src and len(ref) == 1
                           and next(iter(ref)) is self]
                owner.clear()
                events.append("cleared")
            if mode == "fail":
                raise self
            return 17 if mode == "changed" else 7

        def __eq__(self, other):
            raise AssertionError("compared identical objects")

    key = Key()
    src = {key: 1} if kind is dict else kind([key])
    before = sys.getrefcount(key)
    armed = True
    try:
        result = check(id(src), key)
    except Key as error:
        assert mode == "fail" and error is key
        error.__traceback__ = None
    else:
        assert mode != "fail"
        assert result == int(mode == "match" or (mode == "clear" and cls is frozenset))
    assert events == (["hash", "cleared"] if mode in ("clear", "fail") and cls is set
                      else ["hash"])
    assert len(src) == 1 and next(iter(src)) is key
    assert sys.getrefcount(key) == before


for check, cls in [(lib.client_set_new_contains, set), (lib.client_frozen_new_contains, frozenset)]:
    for kind in (set, frozenset, dict):
        for mode in ("match", "changed", "clear", "fail"):
            check_cache_query(check, cls, kind, mode)



def check_dictionary_reentry(make, cls, mode, measured):
    # The candidate only has a dictionary edge on entry. set_add_entry
    # must hold it across the resident's comparison even if the comparison
    # removes that edge and every unvisited key from the source.
    events = []
    armed = False

    class Key(LookupError):
        def __hash__(self):
            if armed:
                raise AssertionError("rehashed a stored dictionary key")
            return 7

        def __eq__(self, other):
            if not armed:
                return False
            assert self is first() and other is second()
            events.append("compare")
            src.clear()
            assert not src and suffix() is None
            events.append("clear")
            if mode == "fail":
                raise other
            return mode == "equal"

    removed = object()
    src = {removed: None}
    src[Key("resident")] = src
    src[Key("candidate")] = None
    src[Key("suffix")] = None
    del src[removed]
    first, second, suffix = map(weakref.ref, src)
    armed = True
    try:
        result = make(id(src))
    except Key as error:
        assert mode == "fail" and error is second()
        error.__traceback__ = None
    else:
        assert mode != "fail"
        count = 1 if mode == "equal" else 2
        if measured:
            assert result == count
        else:
            assert type(result) is cls and len(result) == count
            expected = [first()] if count == 1 else [first(), second()]
            assert {id(key) for key in result} == {id(key) for key in expected}
            del result, expected
    assert not src and events == ["compare", "clear"]
    assert first() is second() is suffix() is None


for make, measure, cls in [
        (lib.client_set_new, lib.client_set_new_size, set),
        (lib.client_frozen_new, lib.client_frozen_new_size, frozenset),
]:
    for mode in ("distinct", "equal", "fail"):
        check_dictionary_reentry(make, cls, mode, False)
        check_dictionary_reentry(measure, cls, mode, True)



for query, cls in [(lib.client_set_new_contains, set), (lib.client_frozen_new_contains, frozenset)]:
    check_dictionary_reentry(lambda ptr: query(ptr, UnreachableProbe()), cls, "fail", False)



# Shallow copies preserve both live entry order and references to the source.
source = lib.client_dict_new()
assert type(source) is dict and not source
marker, first = object(), object()
source[first] = marker
source["hole"] = None
source["self"] = source
del source["hole"]
refs = sys.getrefcount(source), sys.getrefcount(marker)
duplicate = lib.client_dict_copy(source)
assert type(duplicate) is dict and duplicate is not source
assert tuple(duplicate) == (first, "self")
assert duplicate[first] is marker and duplicate["self"] is source
assert (sys.getrefcount(source), sys.getrefcount(marker)) == (refs[0] + 1, refs[1] + 1)
del source["self"]
del duplicate[first]
assert duplicate["self"] is source and duplicate["self"][first] is marker
assert (sys.getrefcount(source), sys.getrefcount(marker)) == refs
del source
assert duplicate["self"][first] is marker
del duplicate


# CPython 3.13.15 goes through dict_merge for a nonempty combined table
# with a custom iteration slot. A direct row copy would miss both callbacks.
events = []


class AlternateCopy(dict):
    def __iter__(self):
        raise AssertionError("the iteration slot is checked but never called")

    def keys(self):
        events.append("keys")
        self.clear()
        return ["synthetic"]

    def __getitem__(self, key):
        events.append(key)
        return marker


alternate = AlternateCopy(original=42)
assert lib.client_dict_copy(alternate) == {"synthetic": marker}
assert not alternate and events == ["keys", "synthetic"]



# Even an exact dict can re-enter comparison on the sparse merge path.
comparison_error = LookupError("copy collision")


class CopyKey:
    reject = False

    def __hash__(self):
        return 1

    def __eq__(self, other):
        if self.reject:
            raise comparison_error
        return self is other


a, b = CopyKey(), CopyKey()
sparse = {a: 1, b: 2, **dict.fromkeys(range(30))}
for key in range(30):
    del sparse[key]
a.reject = True
try:
    lib.client_dict_copy(sparse)
except LookupError as error:
    assert error is comparison_error
else:
    raise AssertionError("sparse copy ignored a failing equality callback")


# Ordered snapshots keep their own references. An items list alone
# retains the original source and keys through its two tuple records.
class SnapshotDict(dict):
    pass


class SnapshotKey:
    pass


def check_snapshots(prefix, cls):
    source = cls()
    first, last, marker = SnapshotKey(), SnapshotKey(), SnapshotKey()
    source[first] = marker
    source[None] = None
    source[last] = source
    del source[None]
    refs = tuple(weakref.ref(obj) for obj in (first, marker, last))
    weak_source = weakref.ref(source) if cls is SnapshotDict else None
    keys = getattr(lib, f"client_{prefix}_keys")(source)
    values = getattr(lib, f"client_{prefix}_values")(source)
    items = getattr(lib, f"client_{prefix}_items")(source)
    assert all(type(snapshot) is list for snapshot in (keys, values, items))
    assert keys == [first, last] and values[0] is marker and values[1] is source
    assert len(items) == 2 and all(type(pair) is tuple for pair in items)
    assert items[0][0] is first and items[0][1] is marker
    assert items[1][0] is last and items[1][1] is source
    source.clear()
    del keys, values, source, first, marker, last
    assert items[0][0] is refs[0]() and items[0][1] is refs[1]()
    assert items[1][0] is refs[2]() and not items[1][1]
    if weak_source is not None:
        assert items[1][1] is weak_source()
    del items
    assert all(ref() is None for ref in refs)
    assert weak_source is None or weak_source() is None


check_snapshots("dict", dict)
check_snapshots("dict", SnapshotDict)
check_snapshots("mapping", dict)


class OverrideItems(dict):
    def items(self):
        return self.custom


class ListResult(list):
    pass


custom = OverrideItems(original=1)
custom.custom = [custom]
assert lib.client_mapping_items(custom) is custom.custom
assert lib.client_dict_items(custom) == [("original", 1)]
custom.custom = ListResult([custom])
projected = lib.client_mapping_items(custom)
assert type(projected) is list and projected is not custom.custom and projected[0] is custom
del custom.custom, projected


def failing_items():
    yield marker
    custom.clear()
    raise failure


custom.custom = failing_items()
try:
    lib.client_mapping_items(custom)
except LookupError as error:
    assert error is failure and not custom
    error.__traceback__ = None
else:
    raise AssertionError("lost the projection iterator's exception")



def check_resurrection(clear):
    # In a combined table the old key then value are released in row order.
    source = {}
    seen = []

    class Reenter:
        def __init__(self, name):
            self.name = name

        def __del__(self):
            seen.append((self.name, tuple(k.name for k in source)))
            if not source:
                source[self] = self

    source[None] = None
    source[object()] = Reenter("value")
    source[Reenter("key")] = source
    del source[None]
    result = clear(source)
    assert seen == [("value", ()), ("key", ("value",))]
    assert len(source) == 1
    if result is None:
        result = list(source)
    assert len(result) == 1 and result[0].name == "value"
    assert source[result[0]] is result[0]
    ref = weakref.ref(result[0])
    del result
    assert ref() is not None
    source.clear()
    assert ref() is None and len(seen) == 2


check_resurrection(lib.client_dict_clear)
check_resurrection(lib.client_clear_keys)



# Fast conversion paths, including the canonical empty tuple.
def check_copies():
    key, value = object(), object()
    mapping = {key: 0, None: None, value: 1}
    del mapping[None]
    listed = lib.client_sequence_list(mapping)
    assert type(listed) is list and listed == [key, value]
    converted = lib.client_sequence_tuple(listed)
    assert type(converted) is tuple and converted == (key, value)
    before = sys.getrefcount(converted)
    second = lib.client_sequence_tuple(converted)
    assert second is converted and sys.getrefcount(converted) == before + 1
    del second
    assert sys.getrefcount(converted) == before
    for source in (listed, converted):
        copied = lib.client_sequence_list(source)
        assert copied is not source and copied[0] is key and copied[1] is value
        copied.clear()
        assert len(source) == 2

    empty = lib.client_sequence_list({})
    singleton = lib.client_list_tuple(empty)
    assert singleton == () and lib.client_sequence_tuple(empty) is singleton
    assert lib.client_sequence_tuple(singleton) is singleton

    source = []
    source.append(source)
    snapshot = lib.client_list_tuple(source)
    source.clear()
    assert snapshot[0] is source and not snapshot[0]


check_copies()


class SelfIterator(list):
    def __iter__(self):
        events.append("iter")
        return iter([self])

    def __len__(self):
        events.append("len")
        return 0


special = SelfIterator([marker, None])
events = []
direct = lib.client_list_tuple(special)
assert not events and direct == (marker, None)
for convert in (lib.client_sequence_tuple, lib.client_sequence_list):
    events.clear()
    result = convert(special)
    assert events == ["iter", "len"] and len(result) == 1 and result[0] is special


# __length_hint__ is an internal step of these Stable ABI functions.
# The iterator may be a separate object with entirely different slots.
def check_hints(convert):
    log = []
    item = object()

    class Cursor:
        done = False

        def __iter__(self):
            return self

        def __length_hint__(self):
            raise AssertionError("estimated the iterator instead of the source")

        def __next__(self):
            log.append("next")
            if self.done:
                raise StopIteration
            self.done = True
            return item

    class Source:
        def __iter__(self):
            log.append("iter")
            return Cursor()

    class Number(int):
        def __index__(self):
            raise AssertionError("reconverted an int subclass")

        def __del__(self):
            log.append("drop number")

    class Bound:
        def __call__(self):
            log.append("call")
            return Number(0)

        def __del__(self):
            log.append("drop bound")

    class Descriptor:
        def __get__(self, instance, owner):
            assert isinstance(instance, Source)
            log.append("lookup")
            return Bound()

    class Fallback(Source):
        def __len__(self):
            log.append("len")
            type(self).__length_hint__ = Descriptor()
            raise TypeError("retry")

    def succeed(source, order):
        log.clear()
        result = convert(source)
        assert len(result) == 1 and result[0] is item
        assert log == ["iter", *order, "next", "next"], log

    def fail(source, exc, order):
        log.clear()
        try:
            convert(source)
        except exc:
            assert log == ["iter", *order], log
        else:
            raise AssertionError(f"expected {exc}")

    succeed(Source(), [])
    succeed(Fallback(), ["len", "lookup", "call", "drop bound", "drop number"])

    class Primary(Source):
        __length_hint__ = Descriptor()

        def __len__(self):
            log.append("len")
            return 4

    class Broken(Primary):
        def __len__(self):
            log.append("len")
            raise LookupError

    class LookupFault(Source):
        @property
        def __length_hint__(self):
            log.append("lookup")
            raise TypeError("descriptor")

    class Answer(Source):
        def __init__(self, value):
            self.value = value

        def __length_hint__(self):
            log.append("call")
            if isinstance(self.value, type):
                raise self.value
            return self.value

    class IndexOnly:
        def __index__(self):
            raise AssertionError("used __index__ on a non-integer hint")

    succeed(Primary(), ["len"])
    fail(Broken(), LookupError, ["len"])
    fail(LookupFault(), TypeError, ["lookup"])
    for ignored in (TypeError, NotImplemented, True, False, 0, 8):
        succeed(Answer(ignored), ["call"])
    for value, expected in (
        (IndexOnly(), TypeError),
        (LookupError, LookupError),
        (-1, ValueError),
        (-sys.maxsize - 1, ValueError),
        (-sys.maxsize - 2, OverflowError),
        (sys.maxsize + 1, OverflowError),
    ):
        fail(Answer(value), expected, ["call"])

    class Alias(Source):
        @property
        def __length_hint__(self):
            log.append("lookup")
            return self

        def __call__(self):
            log.append("call")
            return self

    source = Alias()
    before = sys.getrefcount(source)
    fail(source, TypeError, ["lookup", "call"])
    assert sys.getrefcount(source) == before


check_hints(lib.client_sequence_list)
check_hints(lib.client_sequence_tuple)



def check_iteration_cleanup(convert, releases):
    events = []

    class Item:
        def __del__(self):
            events.append("item")

    class Cursor:
        done = False

        def __next__(self):
            if not self.done:
                self.done = True
                events.append("yield")
                return Item()
            # Keep the exception traceback from rooting the cursor.
            del self
            events.append("fail")
            raise LookupError("iterator")

        def __del__(self):
            events.append("cursor")

    class Input:
        def __iter__(self):
            events.append("open")
            return Cursor()

        def __length_hint__(self):
            events.append("estimate")
            return self.hint

    # The cursor and item are held only by the conversion. Their finalizers
    # expose which one the failing operation releases first.
    for hint in (0, 1, 16):
        events.clear()
        source = Input()
        source.hint = hint
        try:
            convert(source)
        except LookupError as error:
            assert error.args == ("iterator",)
            assert events == ["open", "estimate", "yield", "fail", *releases], events
        else:
            raise AssertionError("iterator failure was ignored")

    events.clear()
    source.hint = -1
    try:
        convert(source)
    except ValueError:
        assert events == ["open", "estimate", "cursor"], events
    else:
        raise AssertionError("invalid hint accepted")

    class Same:
        def __iter__(self):
            events.append("open")
            return self

        def __next__(self):
            raise AssertionError("advanced after a failing hint")

        @property
        def __length_hint__(self):
            events.append("lookup")
            return self

        def __call__(self):
            events.append("call")
            return self

    events.clear()
    source = Same()
    before = sys.getrefcount(source)
    try:
        convert(source)
    except TypeError:
        assert events == ["open", "lookup", "call"], events
    else:
        raise AssertionError("accepted a non-integer hint")
    assert sys.getrefcount(source) == before


check_iteration_cleanup(lib.client_sequence_list, ["cursor", "item"])
check_iteration_cleanup(lib.client_sequence_tuple, ["item", "cursor"])



def check_method_conversion(name):
    project = getattr(lib, "client_mapping_" + name)
    events = []
    token = object()
    stop = None
    problem = None

    def visit(stage):
        events.append(stage)
        if stop == stage:
            raise problem

    class Initial:
        def __iter__(self):
            visit("second acquire")
            return iter((token, token))

        def __next__(self):
            raise AssertionError("the first iterator was advanced")

        def __length_hint__(self):
            visit("hint")
            return 1

        def __del__(self):
            events.append("release iterator")

    class Raw:
        def __iter__(self):
            visit("first acquire")
            return Initial()

        def __del__(self):
            events.append("release raw")

    class Source(dict):
        def override(self):
            visit("method")
            return Raw()

        keys = values = items = override

    result = project(Source(a=0))
    assert type(result) is list and result == [token, token]
    assert events == [
        "method", "first acquire", "release raw", "second acquire",
        "hint", "release iterator",
    ], events

    for stop, problem, replaced in (
        ("method", TypeError("method body"), False),
        ("first acquire", TypeError("bad result"), True),
        ("first acquire", LookupError("callback"), False),
        ("second acquire", TypeError("second iterator"), False),
    ):
        events.clear()
        try:
            project(Source())
        except (LookupError, TypeError) as error:
            if replaced:
                assert type(error) is TypeError and error is not problem
                assert f".{name}() returned a non-iterable" in str(error)
            else:
                assert error is problem
            error.__traceback__ = None
            problem.__traceback__ = None
        else:
            raise AssertionError(f"lost the {stop} exception")
        assert "hint" not in events
        if stop == "second acquire":
            assert events.index("release raw") < events.index(stop)


for projection_name in ("keys", "values", "items"):
    check_method_conversion(projection_name)


def check_remaining_list():
    token = object()
    items = [token, token]
    count = sys.getrefcount(token)
    assert lib.client_remaining_list(iter(items)) == []
    assert sys.getrefcount(token) == count
    again = lib.client_remaining_list(items)
    assert again == items and again is not items
    assert sys.getrefcount(token) == count + 2
    del again
    assert sys.getrefcount(token) == count

    class Captured:
        def __del__(self):
            events.append("release")

    class Source:
        def __iter__(self):
            events.append("acquire")
            if len(events) == fail_on:
                raise problem
            if len(events) == 1:
                held = Captured()
                self.previous = weakref.ref(held)
                return iter([held])
            assert self.previous() is not None
            return iter([token])

    for fail_on in (None, 1, 2):
        events = []
        problem = LookupError("cannot open iterator")
        try:
            result = lib.client_remaining_list(Source())
        except LookupError as error:
            assert fail_on is not None and error is problem
            error.__traceback__ = None
        else:
            assert fail_on is None and result == [token]
        expected = ["acquire"] if fail_on == 1 else ["acquire", "acquire", "release"]
        assert events == expected, events


check_remaining_list()


def check_snapshot_at():
    snapshot = lib.client_snapshot_at
    snapshot.argtypes = [c.py_object, c.c_ssize_t]
    snapshot.restype = c.py_object

    token = object()
    items = [token, token]
    before = sys.getrefcount(token)
    result = snapshot(iter(items), 1)
    assert result is token and sys.getrefcount(token) == before + 1
    del result
    assert sys.getrefcount(token) == before

    class Aliasing:
        def __iter__(self):
            yield self

    source = Aliasing()
    assert snapshot(source, 0) is source
    assert snapshot(CustomList([3]), 0) == 9

    events = []

    class Watched:
        def __init__(self, name):
            self.name = name

        def __del__(self):
            events.append(self.name)

    def values():
        yield Watched("first")
        yield Watched("second")

    item = snapshot(values(), 0)
    assert item.name == "first" and events == ["second"]
    del item
    assert events == ["second", "first"]

    for index in (-1, 2, sys.maxsize):
        events.clear()
        try:
            snapshot(values(), index)
        except IndexError:
            assert sorted(events) == ["first", "second"]
        else:
            raise AssertionError("out-of-range list access succeeded")

    problem = LookupError("conversion aborted")

    def unfinished():
        yield token
        raise problem

    # A yielded prefix does not permit a lookup before iteration finishes.
    try:
        snapshot(unfinished(), 0)
    except LookupError as error:
        assert error is problem
        error.__traceback__ = None
    else:
        raise AssertionError("conversion failure lost")
    assert sys.getrefcount(token) == before


check_snapshot_at()


def check_shared_iterator():
    # Built-in copies leave the iterator still exhausted. A zero hint
    # allows a cached empty tuple on the following conversion.
    class Queue:
        def __init__(self):
            self.step = 0
            self.opens = 0

        def __iter__(self):
            self.opens += 1
            return self

        def __length_hint__(self):
            return 0

        def __next__(self):
            if self.step == 2:
                raise StopIteration
            self.step += 1
            return self

    for build in (lib.client_sequence_list, lib.client_sequence_tuple):
        source = Queue()
        before = sys.getrefcount(source)
        result = build(source)
        assert result[0] is source and result[1] is source
        assert sys.getrefcount(source) == before + 2
        another = lib.client_sequence_list(result)
        assert another is not result and another[0] is source
        assert sys.getrefcount(source) == before + 4 and source.opens == 1
        assert lib.client_sequence_tuple(source) is lib.client_list_tuple([])
        assert source.opens == 2
        del result, another
        assert sys.getrefcount(source) == before


check_shared_iterator()
