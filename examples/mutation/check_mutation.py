"""Mutation, callback effects, and aliasing through the Limited API."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
for name in ("attr_set", "item_set", "dict_set", "attr_delete", "item_delete", "dict_put_remove",
             "dict_delete", "list_append", "append_reverse", "list_reverse", "list_sort", "set_add",
             "set_add_contains", "set_discard", "set_contains", "dict_contains", "set_clear", "set_pop", "set_clear_pop"):
    client = getattr(lib, "client_" + name)
    arity = 3 if name.endswith("_set") or name == "dict_put_remove" else 2
    if name in ("list_reverse", "list_sort", "set_clear", "set_pop", "set_clear_pop"):
        arity = 1
    client.argtypes = [ctypes.py_object] * arity
    client.restype = ctypes.py_object if name in ("set_pop", "set_clear_pop") else ctypes.c_int

for name in ("set_add_size", "set_discard_size"):
    client = getattr(lib, "client_" + name)
    client.argtypes = [ctypes.py_object, ctypes.py_object]
    client.restype = ctypes.c_ssize_t


class Target:
    pass


value = object()
obj = Target()
assert lib.client_attr_set(obj, "value", value) == 0 and obj.value is value
assert lib.client_attr_delete(obj, "value") == 0 and not hasattr(obj, "value")
before = sys.getrefcount(value)
mapping = {}
assert lib.client_item_set(mapping, "x", value) == 0 and mapping["x"] is value
assert sys.getrefcount(value) == before + 1
assert lib.client_item_delete(mapping, "x") == 0 and not mapping
assert sys.getrefcount(value) == before

failure = LookupError("callback failed")


class Overrides(dict):
    def fail(self, *args):
        dict.__setitem__(self, "marker", 0)
        raise failure

    __setitem__ = __delitem__ = __contains__ = fail


mapping = Overrides()
assert lib.client_dict_set(mapping, 1, value) == 0
assert lib.client_dict_contains(mapping, 1) == 1
assert lib.client_dict_delete(mapping, 1) == 0 and not mapping
for fn, args in ((lib.client_item_set, ("x", 2)), (lib.client_item_delete, ("x",))):
    try:
        fn(mapping, *args)
    except LookupError as error:
        assert error is failure
    else:
        raise AssertionError("expected the override to raise")
    assert mapping.pop("marker") == 0

items = [2, 1]
assert lib.client_list_append(items, 3) == 0 and items == [2, 1, 3]
assert lib.client_list_reverse(items) == 0 and items == [3, 1, 2]
assert lib.client_list_sort(items) == 0 and items == [1, 2, 3]
assert lib.client_list_append(items, items) == 0 and items[-1] is items
items.pop()


class CustomList(list):
    def fail(self, *args):
        raise AssertionError("list override was called")

    append = reverse = fail


for initial in [[], [1, 2], [1, 2, 3]]:
    items = CustomList(initial)
    count = sys.getrefcount(value)
    assert lib.client_append_reverse(items, value) == 0
    assert items == [value, *reversed(initial)]
    assert sys.getrefcount(value) == count + 1
    assert lib.client_append_reverse(items, items) == 0
    assert items[0] is items and items[1:] == [*initial, value]
    items.clear()
    assert sys.getrefcount(value) == count


class BadOrder:
    def __lt__(self, other):
        raise failure


try:
    lib.client_list_sort([BadOrder(), BadOrder()])
except LookupError as error:
    assert error is failure
else:
    raise AssertionError("lost the comparison error")

values = set()
assert lib.client_set_add(values, value) == 0
assert lib.client_set_add(values, value) == 0 and len(values) == 1
assert lib.client_set_contains(frozenset(values), value) == 1
assert lib.client_set_discard(values, value) == 1
assert lib.client_set_discard(values, value) == 0
values.add(value)
assert lib.client_set_pop(values) is value and not values
try:
    lib.client_set_pop(values)
except KeyError:
    pass
else:
    raise AssertionError("pop on empty set succeeded")


class Refill:
    def __del__(self):
        values.add("new")


values.add(Refill())
assert lib.client_set_clear(values) == 0 and values == {"new"}


# Dropping an element can insert a replacement before PySet_Pop.
values.clear()
values.add(Refill())
assert lib.client_set_clear_pop(values) == "new" and not values
values.add(1)
try:
    lib.client_set_clear_pop(values)
except KeyError:
    assert not values
else:
    raise AssertionError("pop after clearing an ordinary set succeeded")


class BadHash:
    def __hash__(self):
        raise failure


for fn, container in ((lib.client_set_contains, values), (lib.client_set_add, values),
                      (lib.client_set_discard, values), (lib.client_dict_contains, {})):
    try:
        fn(container, BadHash())
    except LookupError as error:
        assert error is failure
    else:
        raise AssertionError("lost the hash error")


class InstallKey:
    def __init__(self, target, method):
        self.target = target
        self.method = method

    def __index__(self):
        changes.append("convert")
        setattr(self.target, self.method, installed)
        return -3


def installed(self, index, *values):
    changes.append(("installed", index, values))
    return NotImplemented


for method, values in (("__setitem__", (value,)), ("__delitem__", ())):
    class InitiallyEmpty:
        pass

    changes = []
    key = InstallKey(InitiallyEmpty, method)
    operation = lib.client_item_set if values else lib.client_item_delete
    assert operation(InitiallyEmpty(), key, *values) == 0
    assert changes == ["convert", ("installed", -3, values)]


class RawKey:
    def __index__(self):
        raise AssertionError("converted a key on the mapping path")


class SetResult:
    def __del__(self):
        changes.append("release")
        Writes.__delitem__ = installed


class Writes:
    def __setitem__(self, key, value):
        changes.append(("set", key, value))
        return SetResult()

    def __delitem__(self, key):
        raise AssertionError("used the previous deletion method")


writes, key = Writes(), RawKey()
changes.clear()
assert lib.client_item_set(writes, key, writes) == 0
assert lib.client_item_delete(writes, key) == 0
assert changes == [("set", key, writes), "release", ("installed", key, ())]


def remember_index(self, index, value):
    assert value is self
    changes.append(("setter", index))
    return index


def remember_delete(self, key):
    changes.append(("deleter", key))
    return NotImplemented


def remember_get(self, key):
    changes.append(("getter", key))
    return key


class InstallingKey:
    def __index__(self):
        changes.append("install")
        Combined.__setitem__ = remember_index
        Combined.__delitem__ = remember_delete
        return -3


class Combined:
    def __len__(self):
        changes.append("length")
        Combined.__getitem__ = remember_get
        return 2

    def __getitem__(self, key):
        raise AssertionError("used the previous getter")


changes.clear()
combined, key = Combined(), InstallingKey()
assert lib.client_item_set(combined, key, combined) == 0
assert combined[key] is key
assert lib.client_item_delete(combined, key) == 0
assert changes == ["install", "length", ("setter", -1), ("getter", key), ("deleter", key)]


# PyObject_SetAttr can intern an exact name. A str subclass keeps its
# original identity. Both hooks can return the name as their result.
class Name(str):
    pass


class NamedWrites:
    def __setattr__(self, name, value):
        assert self is value
        changes.append(("set name", name))
        return name

    def __delattr__(self, name):
        changes.append(("delete name", name))
        return name


canonical_name = sys.intern("descriptor_field")
original_name = "".join(["descriptor", "_field"])
assert original_name == canonical_name and original_name is not canonical_name
subclass_name = Name(canonical_name)
writer = NamedWrites()
for source, expected in ((original_name, canonical_name), (subclass_name, subclass_name)):
    changes.clear()
    before = sys.getrefcount(expected)
    assert lib.client_attr_set(writer, source, writer) == 0
    assert lib.client_attr_delete(writer, source) == 0
    assert [op for op, name in changes] == ["set name", "delete name"]
    assert all(name is expected for op, name in changes)
    changes.clear()
    assert sys.getrefcount(expected) == before


# The captured descriptor outlives the temporary returned by its setter.
# The next mutation uses the replacement, including its failure path.
class SetterResult:
    def __del__(self):
        changes.append(("release result", vars(Managed)[canonical_name] is replacement))


class ManagedDescriptor:
    def __init__(self, first):
        self.first = first

    def __set__(self, obj, value):
        assert obj is value and self is not replacement
        changes.append("set descriptor")
        Managed.descriptor_field = replacement
        return SetterResult()

    def __delete__(self, obj):
        assert self is replacement
        changes.append("delete descriptor")
        raise failure

    def __del__(self):
        if self.first:
            changes.append("release descriptor")


class Managed:
    descriptor_field = ManagedDescriptor(True)


managed, replacement = Managed(), ManagedDescriptor(False)
changes.clear()
assert lib.client_attr_set(managed, original_name, managed) == 0
assert changes == ["set descriptor", ("release result", True), "release descriptor"]
try:
    lib.client_attr_delete(managed, original_name)
except LookupError as error:
    assert error is failure
else:
    raise AssertionError("lost the replacement descriptor's error")
assert changes[-1] == "delete descriptor"


# Reentrant key comparisons can invalidate an entire table or just
# remove the resident key. A retry keeps the original query hash.
probe_error = KeyError("comparison failed")


class ProbeQuery:
    def __hash__(self):
        probe_events.append("hash")
        return 2


class ProbeKey:
    def __hash__(self):
        return 2

    def __eq__(self, other):
        assert other is probe_key
        probe_events.append("equal")
        if probe_case == "resize":
            if probe_events.count("equal") > 1:
                return True
            if isinstance(table, dict):
                table.update((k, k) for k in range(100, 114))
                for k in range(100, 114):
                    del table[k]
            else:
                table.update(range(100, 114))
                for k in range(100, 114):
                    table.remove(k)
        elif probe_case in ("remove", "error"):
            if isinstance(table, dict):
                del table[self]
            else:
                table.remove(self)
            if probe_case == "error":
                raise probe_error
        return True


probe_key = ProbeQuery()
for client in (lib.client_dict_contains, lib.client_set_contains, lib.client_set_discard):
    for probe_case in ("hit", "resize", "remove", "error"):
        resident = ProbeKey()
        table = {resident: value} if client is lib.client_dict_contains else {resident}
        probe_events = []
        if probe_case == "error":
            try:
                client(table, probe_key)
            except KeyError as error:
                assert error is probe_error
                error.__traceback__ = None
            else:
                raise AssertionError("lost comparison error after removal")
        else:
            assert client(table, probe_key) == (probe_case != "remove")
        comparisons = 2 if probe_case == "resize" else 1
        assert probe_events == ["hash"] + ["equal"] * comparisons
        stays = client is not lib.client_set_discard and probe_case in ("hit", "resize")
        assert (resident in table) == stays


# Equality removes the original key. Dropping its last reference
# reinserts the query itself, which a restarted discard must remove.
class FinalizingProbeKey(ProbeKey):
    def __del__(self):
        probe_events.append("release")
        if isinstance(table, dict):
            table[probe_key] = value
        else:
            table.add(probe_key)


probe_case = "remove"
for client in (lib.client_dict_contains, lib.client_set_contains, lib.client_set_discard):
    table = {FinalizingProbeKey(): value} if client is lib.client_dict_contains else {FinalizingProbeKey()}
    probe_events = []
    assert client(table, probe_key) == 1
    assert probe_events == ["hash", "equal", "release", "hash"]
    assert len(table) == (client is not lib.client_set_discard)
    if table:
        assert next(iter(table)) is probe_key

# A write probes the current table, retaining the incoming references
# across callbacks. Equal but nonidentical keys keep the resident on a
# hit. An equality callback may remove it, resize, or raise after removal.
for client, values in ((lib.client_dict_set, (value,)), (lib.client_dict_delete, ())):
    for probe_case in ("hit", "resize", "remove", "error"):
        resident = ProbeKey()
        table = {resident: object()}
        probe_events = []
        before = sys.getrefcount(value)
        try:
            result = client(table, probe_key, *values)
        except KeyError as error:
            if probe_case == "error":
                assert error is probe_error
                error.__traceback__ = None
            else:
                assert not values and probe_case == "remove"
                assert error.args[0] is probe_key
            assert not table
        else:
            assert result == 0 and probe_case != "error"
            if values:
                expected = probe_key if probe_case == "remove" else resident
                assert len(table) == 1 and next(iter(table)) is expected
                assert next(iter(table.values())) is value
            else:
                assert probe_case != "remove" and not table
        assert probe_events == ["hash", "equal"] + ["equal"] * (probe_case == "resize")
        assert sys.getrefcount(value) == before + bool(table)


class WriteHashError:
    def __hash__(self):
        probe_events.append("hash")
        raise probe_error


for client, values in ((lib.client_dict_set, (value,)), (lib.client_dict_delete, ())):
    table = {}
    probe_events = []
    before = sys.getrefcount(value)
    try:
        client(table, WriteHashError(), *values)
    except KeyError as error:
        assert error is probe_error
        error.__traceback__ = None
    else:
        raise AssertionError("write ignored a failed hash")
    assert sys.getrefcount(value) == before
    assert not table and probe_events == ["hash"]


# A displaced value observes the committed replacement before
# PyDict_SetItem returns, and can immediately replace it again.
class Displaced:
    def __del__(self):
        probe_events.append(("displaced", next(iter(table.values())) is value))
        table[resident] = "changed"


class UpdatingKey(ProbeKey):
    __hash__ = ProbeKey.__hash__

    def __eq__(self, other):
        probe_events.append("equal")
        table[self] = Displaced()
        return True


resident = UpdatingKey()
table = {resident: object()}
before = sys.getrefcount(value)
probe_events = []
assert lib.client_dict_set(table, probe_key, value) == 0
assert probe_events == ["hash", "equal", ("displaced", True)]
assert sys.getrefcount(value) == before
assert next(iter(table)) is resident and table[resident] == "changed"


# Deletion detaches both references before the first release. The
# resident key can insert a new item while the old value is still live.
class ReappearingKey(ProbeKey):
    def __del__(self):
        probe_events.append(("key", len(table)))
        table[probe_key] = "reinserted"


class DeletedValue:
    def __del__(self):
        probe_events.append(("value", next(iter(table.values()))))
        table[probe_key] = "updated"


probe_case = "resize"
table = {ReappearingKey(): DeletedValue()}
probe_events = []
assert lib.client_dict_delete(table, probe_key) == 0
assert probe_events == ["hash", "equal", "equal", ("key", 0), "hash",
                        ("value", "reinserted"), "hash"]
assert len(table) == 1 and next(iter(table)) is probe_key
assert next(iter(table.values())) == "updated"


class WriteFinalizer(ProbeKey):
    def __del__(self):
        probe_events.append("release")
        table[probe_key] = "new"


probe_case = "remove"
for client, values in ((lib.client_dict_set, (value,)), (lib.client_dict_delete, ())):
    table = {WriteFinalizer(): object()}
    probe_events = []
    assert client(table, probe_key, *values) == 0
    assert probe_events == ["hash", "equal", "release", "hash"]
    assert bool(table) == bool(values)
    if table:
        assert next(iter(table)) is probe_key and next(iter(table.values())) is value


# A same-value update must neither drop the resident nor change
# the number of strong references to that value.
table = {FinalizingProbeKey(): object()}
probe_events = []
before = sys.getrefcount(value)
assert lib.client_dict_set(table, probe_key, value) == 0
assert probe_events == ["hash", "equal", "release", "hash"]
assert next(iter(table)) is probe_key and sys.getrefcount(value) == before + 1
assert lib.client_dict_delete(table, probe_key) == 0
assert sys.getrefcount(value) == before


class ClearingKey(ProbeKey):
    __hash__ = ProbeKey.__hash__

    def __eq__(self, other):
        probe_events.append("equal")
        table.clear()
        return True


# Clearing during a search replaces the backing allocation with empty
# keys. Insertion must handle that layout even with a non-Unicode query.
table = {ClearingKey(): object()}
probe_events = []
assert lib.client_dict_set(table, probe_key, value) == 0
assert probe_events == ["hash", "equal"]
assert next(iter(table)) is probe_key and next(iter(table.values())) is value


# The generated two-call client reuses its original key and value.
# A setter error skips deletion. A setter's successful replacement
# can itself trigger deletion before the client's second call.
table = {}
before = sys.getrefcount(value)
probe_events = []
assert lib.client_dict_put_remove(table, probe_key, value) == 0
assert not table and probe_events == ["hash", "hash"]
try:
    lib.client_dict_put_remove(table, WriteHashError(), value)
except KeyError as error:
    assert error is probe_error
    error.__traceback__ = None
else:
    raise AssertionError("missing first call error")
assert probe_events == ["hash", "hash", "hash"] and not table


class RemoveReplacement:
    def __del__(self):
        probe_events.append(("clear", next(iter(table.values())) is value))
        table.clear()


table = {probe_key: RemoveReplacement()}
probe_events = []
try:
    lib.client_dict_put_remove(table, probe_key, value)
except KeyError as error:
    assert error.args[0] is probe_key
else:
    raise AssertionError("missing second call error")
assert probe_events == ["hash", ("clear", True), "hash"] and not table
assert sys.getrefcount(value) == before



# Insertion accepts true equality before rechecking the table.
# In particular, successful insertion can leave an empty set.
for probe_case in ("hit", "resize", "remove", "error"):
    resident = ProbeKey()
    table = {resident}
    probe_events = []
    before = sys.getrefcount(probe_key)
    try:
        status = lib.client_set_add(table, probe_key)
    except KeyError as error:
        assert probe_case == "error" and error is probe_error
        error.__traceback__ = None
    else:
        assert probe_case != "error" and status == 0
    assert probe_events == ["hash", "equal"]
    assert sys.getrefcount(probe_key) == before
    if probe_case in ("hit", "resize"):
        assert len(table) == 1 and next(iter(table)) is resident
    else:
        assert not table

probe_case = "remove"
table = {FinalizingProbeKey()}
probe_events = []
assert lib.client_set_add(table, probe_key) == 0
assert probe_events == ["hash", "equal", "release", "hash"]
assert next(iter(table)) is probe_key


class AddQuery:
    def __hash__(self):
        probe_events.append("hash")
        return 0


class KeepProbing:
    def __hash__(self):
        return 0

    def __eq__(self, other):
        assert other is adding
        probe_events.append("equal")
        if probe_case == "stale":
            table.remove(self)
        elif probe_events.count("equal") == 1:
            table.add(8)
        return False


adding = AddQuery()
probe_case = "stale"
table = {KeepProbing()}
probe_events = []
assert lib.client_set_add(table, adding) == 0
assert probe_events == ["hash", "equal"]
assert len(table) == 1 and next(iter(table)) is adding

# An earlier tombstone can become occupied during equality. The saved
# slot then fails validation even though the resident is unchanged.
probe_case = "filled"
resident = KeepProbing()
table = {8, resident}
table.remove(8)
probe_events = []
assert lib.client_set_add(table, adding) == 0
assert probe_events == ["hash", "equal", "equal"]
assert len(table) == 3 and 8 in table and any(x is adding for x in table)


# The second C call sees the actual table left by successful insertion.
# A failure in either call propagates through the shared -1 sentinel.
for probe_case in ("hit", "remove", "error"):
    resident = ProbeKey()
    table = {resident}
    probe_events = []
    try:
        status = lib.client_set_add_contains(table, probe_key)
    except KeyError as error:
        assert probe_case == "error" and error is probe_error
        error.__traceback__ = None
        assert probe_events == ["hash", "equal"]
    else:
        assert probe_case != "error" and status == (probe_case == "hit")
        assert probe_events == (["hash", "equal", "hash", "equal"] if status
                                else ["hash", "equal", "hash"])


class SecondHash:
    def __hash__(self):
        probe_events.append("hash")
        if len(probe_events) == 2:
            raise probe_error
        return 5


table = set()
probe_events = []
second = SecondHash()
try:
    lib.client_set_add_contains(table, second)
except KeyError as error:
    assert error is probe_error
    error.__traceback__ = None
else:
    raise AssertionError("lost second hash failure")
assert probe_events == ["hash", "hash"] and next(iter(table)) is second


# Clear detaches the old table before releasing either key. A callback
# can refill the new table without modifying the original release order.
class Retired:
    def __init__(self, h):
        self.h = h

    def __hash__(self):
        return self.h

    def __del__(self):
        probe_events.append((self.h, tuple(table)))
        if self.h == 1:
            table.add(5)


probe_events = []
table = {Retired(6), Retired(1)}
assert lib.client_set_clear_pop(table) == 5 and not table
assert probe_events == [(1, ()), (6, (5,))]


# Direct payload reads bypass the Python length override. An update
# can still enter Python through a key before the read takes place.
class MeasuredSet(set):
    def __len__(self):
        raise AssertionError("entered a length override")

    def add(self, key):
        raise AssertionError("entered an add override")

    def discard(self, key):
        raise AssertionError("entered a discard override")


class EditingHash:
    def __hash__(self):
        probe_events.append("hash")
        set.add(table, 12)
        set.add(table, 13)
        if probe_case == "error":
            raise probe_error
        return 7


table = MeasuredSet()
assert lib.client_set_add_size(table, 1) == 1
assert lib.client_set_add_size(table, 1) == 1
assert lib.client_set_discard_size(table, 1) == 0
assert lib.client_set_discard_size(table, 1) == 0
assert lib.client_set_add_size(table, 9) == 1

for change in (lib.client_set_add_size, lib.client_set_discard_size):
    for probe_case in ("edit", "error"):
        table = MeasuredSet()
        probe_events = []
        item = EditingHash()
        try:
            size = change(table, item)
        except KeyError as error:
            assert probe_case == "error" and error is probe_error
            error.__traceback__ = None
            assert set.__len__(table) == 2
        else:
            assert probe_case == "edit"
            inserted = change is lib.client_set_add_size
            assert size == set.__len__(table) == 2 + inserted
            assert any(k is item for k in table) == inserted
        assert probe_events == ["hash"]
