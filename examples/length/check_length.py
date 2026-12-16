"""Exercise the C client and slot in a live CPython interpreter."""

import ctypes
import sys
from types import FunctionType

lib = ctypes.PyDLL(sys.argv[1])
lib.make_box_type.argtypes = []
lib.make_box_type.restype = ctypes.py_object
lib.client_length.argtypes = [ctypes.py_object]
lib.client_length.restype = ctypes.c_ssize_t

Box = lib.make_box_type()
assert Box.__module__ == "snakeeyes" and Box.__name__ == "Box"
assert lib.client_length(Box()) == 7


class Reentrant:
    def __len__(self):
        return 1 + lib.client_length(Box())


assert lib.client_length(Reentrant()) == 8

# Special-method lookup bypasses the instance field. Ordinary lookup sees it.
shadow = Reentrant()
shadow.__len__ = lambda: 99
assert shadow.__len__() == 99
assert lib.client_length(shadow) == 8

failure = ValueError("length failed")


class Failing:
    def __len__(self):
        raise failure


try:
    lib.client_length(Failing())
except ValueError as error:
    assert error is failure
else:
    raise AssertionError("client_length swallowed the callback exception")

lib.client_length_alias.argtypes = [ctypes.py_object]
lib.client_length_alias.restype = ctypes.c_ssize_t
assert lib.client_length_alias(Reentrant()) == 8

# The concrete APIs measure built-in storage, including on a subclass.
def unexpected_len(self):
    raise AssertionError("concrete size dispatched to __len__")


for family, value, expected in [
    (dict, {"a": 1, "b": 2}, 2),
    (set, [1, 1, 2], 2),
    (frozenset, [3, 3], 1),
    (bytearray, b"a\x00b", 3),
    (list, [1, 2], 2),
    (tuple, (3,), 1),
    (bytes, b"a\x00b", 3),
    (str, "🐍e\u0301", 3),
]:
    name = {str: "unicode", frozenset: "set"}.get(family, family.__name__)
    client = getattr(lib, f"client_{name}_size")
    client.argtypes = [ctypes.py_object]
    client.restype = ctypes.c_ssize_t
    subtype = type("Override", (family,), {"__len__": unexpected_len})
    assert client(family()) == 0
    assert client(subtype(value)) == expected

for protocol, missing in (("sequence", {}), ("mapping", Box())):
    for spelling in ("size", "length"):
        client = getattr(lib, f"client_{protocol}_{spelling}")
        client.argtypes = [ctypes.py_object]
        client.restype = ctypes.c_ssize_t
        assert client(Reentrant()) == 8
        assert client([3, 4]) == 2
        try:
            client(missing)
        except TypeError:
            pass
        else:
            raise AssertionError("fell back to the other length protocol")
        try:
            client(Failing())
        except ValueError as error:
            assert error is failure
        else:
            raise AssertionError("lost the length error")

lib.client_list_size_after_len.argtypes = [ctypes.py_object]
lib.client_list_size_after_len.restype = ctypes.c_ssize_t


class ResizingList(list):
    def __len__(self):
        self.append(7)
        return 99


obj = ResizingList([3])
assert lib.client_list_size_after_len(obj) == 2
assert lib.client_list_size_after_len(obj) == 3
assert obj == [3, 7, 7]


class FailingList(list):
    def __len__(self):
        self.clear()
        raise failure


obj = FailingList([3])
try:
    lib.client_list_size_after_len(obj)
except ValueError as error:
    assert error is failure and obj == []
else:
    raise AssertionError("lost the __len__ exception after a mutating callback")


lib.client_append_length.argtypes = [ctypes.py_object]
lib.client_append_length.restype = ctypes.c_ssize_t

item = object()
obj = [item, item]
assert lib.client_append_length(obj) == 3
assert obj[0] is obj[1] is item and obj[2] is obj
obj.clear()


class AppendingList(list):
    def append(self, item):
        raise AssertionError("PyList_Append called the Python override")

    def __len__(self):
        assert self[-1] is self
        return 7


obj = AppendingList([item, item])
assert lib.client_append_length(obj) == 7
assert list.__len__(obj) == 3
obj.clear()

obj = FailingList([item, item])
try:
    lib.client_append_length(obj)
except ValueError as error:
    assert error is failure and obj == []
else:
    raise AssertionError("lost the exception raised after appending")


# The slot is a generated C function. Its length and the built-in
# storage length differ, and both calls mutate the same list.
lib.make_append_box_type.argtypes = []
lib.make_append_box_type.restype = ctypes.py_object
AppendBox = lib.make_append_box_type()

# Inherited list mp_length tests storage. PyObject_Size instead uses
# this class's overriding sq_length, which appends before returning 7.
obj = AppendBox()
assert not obj and lib.client_list_size(obj) == 0
assert lib.client_length(obj) == 7 and lib.client_list_size(obj) == 1
assert bool(obj) and obj[0] is obj and lib.client_list_size(obj) == 1
obj.clear()

obj = AppendBox([item, item])
assert lib.client_list_size(obj) == 2
assert lib.client_length(obj) == 7
assert lib.client_list_size(obj) == 3
assert obj[0] is obj[1] is item and obj[2] is obj
assert lib.client_list_size_after_len(obj) == 4
assert obj[2] is obj[3] is obj
obj.clear()

# This is a borrowed result. Keep its owning list alive and inspect
# only the returned address.
lib.client_item_after_len.argtypes = [ctypes.py_object]
lib.client_item_after_len.restype = ctypes.c_void_p
obj = AppendBox([item, item])
assert lib.client_item_after_len(obj) == id(obj)
assert list.__len__(obj) == 3 and obj[0] is obj[1] is item and obj[2] is obj
obj.clear()

try:
    lib.client_item_after_len(FailingList([item, item]))
except ValueError as error:
    assert error is failure
else:
    raise AssertionError("an indexed read replaced the length error")

try:
    lib.client_item_after_len([item, item])
except IndexError:
    pass
else:
    raise AssertionError("the third element should be absent")


# nb_bool wins over the nonzero length method. Each call appends once.
lib.make_truth_box_type.argtypes = []
lib.make_truth_box_type.restype = ctypes.py_object
TruthBox = lib.make_truth_box_type()
obj = TruthBox([item, item])
alias = obj
assert bool(obj) is False
assert lib.client_list_size(alias) == 3 and alias[2] is obj
assert not alias
assert lib.client_list_size(obj) == 4 and obj[3] is alias
assert lib.client_length(obj) == 7
assert lib.client_list_size(alias) == 5 and alias[4] is obj
obj.clear()


# Exercise truth and size in one translated client. Either method
# may mutate the list, and the second sees the post-test receiver.
lib.client_guarded_length.argtypes = [ctypes.py_object]
lib.client_guarded_length.restype = ctypes.c_ssize_t

obj = AppendBox()
assert lib.client_guarded_length(obj) == 0 and lib.client_list_size(obj) == 0
obj = AppendBox([item, item])
assert lib.client_guarded_length(obj) == 7 and lib.client_list_size(obj) == 3
assert obj[0] is obj[1] is item and obj[2] is obj
obj.clear()

obj = TruthBox([item, item])
assert lib.client_guarded_length(obj) == 0 and lib.client_list_size(obj) == 3
assert obj[0] is obj[1] is item and obj[2] is obj
obj.clear()


class GuardedList(list):
    def __bool__(self):
        self.append("truth")
        if self.fail_at == "truth":
            raise failure
        return True

    def __len__(self):
        assert self[-1] == "truth"
        self.append("size")
        if self.fail_at == "size":
            raise failure
        return list.__len__(self)


for fail_at in (None, "truth", "size"):
    obj = GuardedList([item])
    obj.fail_at = fail_at
    try:
        n = lib.client_guarded_length(obj)
    except ValueError as error:
        assert fail_at and error is failure
    else:
        assert fail_at is None and n == 3
    assert obj == ([item, "truth"] if fail_at == "truth" else [item, "truth", "size"])


# Both arguments are borrowed. On normal return the client owns
# one reference to the selected operand, even when the inputs alias.
decref = ctypes.pythonapi.Py_DecRef
decref.argtypes = [ctypes.c_void_p]
decref.restype = None


class Fallback:
    def __bool__(self):
        raise AssertionError("the right operand was tested")


class ClearOnTest(list):
    def __bool__(self):
        self.clear()
        return False


for choose, second_on_true in ((lib.client_object_and, True), (lib.client_object_or, False)):
    choose.argtypes = [ctypes.py_object, ctypes.py_object]
    choose.restype = ctypes.c_void_p

    for nonempty in (False, True):
        for same in (False, True):
            left = AppendBox([item, item] if nonempty else [])
            right = left if same else Fallback()
            expected = right if nonempty == second_on_true else left
            refs = sys.getrefcount(left), sys.getrefcount(right)
            result = choose(left, right)
            assert result == id(expected)
            assert list.__len__(left) == (2 if nonempty else 0)
            assert sys.getrefcount(left) == refs[0] + (expected is left)
            assert sys.getrefcount(right) == refs[1] + (expected is right)
            decref(result)
            assert refs == (sys.getrefcount(left), sys.getrefcount(right))

    right = Fallback()
    left = ClearOnTest([right, right])
    before = sys.getrefcount(right)
    result = choose(left, right)
    assert result == id(left if second_on_true else right) and left == []
    assert sys.getrefcount(right) == before - 2 + (not second_on_true)
    decref(result)
    assert sys.getrefcount(right) == before - 2

    for same in (False, True):
        left = TruthBox([item, item])
        right = left if same else Fallback()
        before = sys.getrefcount(left)
        result = choose(left, right)
        assert result == id(left if second_on_true else right)
        assert list.__len__(left) == 3 and left[2] is left
        assert sys.getrefcount(left) == before + 1 + (same or second_on_true)
        decref(result)
        left.clear()
        assert sys.getrefcount(left) == before

    right = Fallback()
    left = GuardedList([item])
    left.fail_at = "truth"
    before = sys.getrefcount(right)
    try:
        choose(left, right)
    except ValueError as error:
        assert error is failure and left == [item, "truth"]
    else:
        raise AssertionError("the operand selector dropped the truth error")
    assert sys.getrefcount(right) == before


# The truth call uses the saved count. It can choose the now-empty
# receiver, whose next count can differ without another mutation.
class DrainingList(list):
    def __init__(self, nonempty):
        super().__init__()
        self.observed = []
        if nonempty:
            self.append(self)

    def __len__(self):
        count = list.__len__(self)
        self.observed.append(count)
        self.clear()
        return count


for nonempty in (False, True):
    left = DrainingList(nonempty)
    assert lib.client_guarded_length(left) == 0
    assert left.observed == ([1, 0] if nonempty else [0])
    assert list.__len__(left) == 0

    for choose, second_on_true in ((lib.client_object_and, True), (lib.client_object_or, False)):
        for same in (False, True):
            left = DrainingList(nonempty)
            right = left if same else Fallback()
            expected = right if nonempty == second_on_true else left
            before = sys.getrefcount(expected)
            result = choose(left, right)
            try:
                assert result == id(expected)
                assert list.__len__(left) == 0 and left.observed == [int(nonempty)]
                # The list lost its self-edge. The client gained one root.
                removed = int(nonempty and expected is left)
                assert sys.getrefcount(expected) == before - removed + 1
                if expected is left:
                    assert lib.client_length(expected) == 0
                    assert left.observed == [int(nonempty), 0]
                else:
                    try:
                        lib.client_length(expected)
                    except TypeError:
                        assert left.observed == [int(nonempty)]
                    else:
                        raise AssertionError("fallback unexpectedly supported len")
            finally:
                decref(result)
            assert sys.getrefcount(expected) == before - removed


# Size reads on a list subclass can use distinct effective operations.
def check_size_protocols():
    class ReversingList(list):
        def __len__(self):
            self.reverse()
            return list.__len__(self)

    for api in (lib.client_length, lib.client_length_alias,
                lib.client_sequence_size, lib.client_sequence_length,
                lib.client_mapping_size, lib.client_mapping_length):
        target = ReversingList([5, 5, 4])
        assert lib.client_list_size(target) == 3 and target == [5, 5, 4]
        assert api(target) == 3 and target == [4, 5, 5]

    target = ReversingList([5, 5, 4])
    assert lib.client_item_after_len(target) == id(target[2])
    assert target == [4, 5, 5]

    # AppendBox overrides the sequence slot and inherits list's mapping
    # slot. Object size must prefer the former when both are present.
    for size, sequence, mapping in (
        (lib.client_length, lib.client_sequence_size, lib.client_mapping_size),
        (lib.client_length_alias, lib.client_sequence_length, lib.client_mapping_length),
    ):
        target = AppendBox([5, 5])
        assert mapping(target) == 2 and target == [5, 5]
        assert size(target) == 7 and mapping(target) == 3
        assert sequence(target) == 7 and mapping(target) == 4
        assert target[2] is target and target[3] is target
        target.clear()

    # This wrapper reads the third entry only after the callback
    # succeeds. The callback changed the row even on the index miss.
    target = AppendBox([5])
    try:
        lib.client_item_after_len(target)
    except IndexError:
        assert lib.client_list_size(target) == 2 and target[1] is target
    else:
        raise AssertionError("expected an index miss after append")
    assert lib.client_item_after_len(target) == id(target)
    assert lib.client_list_size(target) == 3 and target[2] is target
    target.clear()


check_size_protocols()

def check_append_indices():
    get = ctypes.pythonapi.PySequence_GetItem
    get.argtypes = [ctypes.py_object, ctypes.c_ssize_t]
    get.restype = ctypes.c_void_p
    delete = ctypes.pythonapi.PySequence_DelItem
    delete.argtypes = get.argtypes
    delete.restype = ctypes.c_int
    replace = ctypes.pythonapi.PySequence_SetItem
    replace.argtypes = [*get.argtypes, ctypes.py_object]
    replace.restype = ctypes.c_int

    # The callback reports seven even though it appends to a short
    # list. Adjust -6 to index 1 and acquire the just-added self edge.
    target = AppendBox([5])
    initial = sys.getrefcount(target)
    alias = get(target, -6)
    try:
        assert alias == id(target) and target == [5, target]
        assert sys.getrefcount(target) == initial + 2
        assert delete(target, -5) == 0 and target == [5, target]
        try:
            get(target, -1)
        except IndexError:
            assert target == [5, target, target]
        else:
            raise AssertionError("expected adjusted index 6 to be out of range")
        assert replace(target, -4, 4) == 0 and target == [5, target, target, 4]
        value = get(target, 3)
        try:
            assert value == id(target[3]) and lib.client_list_size(target) == 4
        finally:
            decref(value)
        target.clear()
        assert sys.getrefcount(target) == initial + 1
    finally:
        decref(alias)
    assert sys.getrefcount(target) == initial


check_append_indices()


def check_guarded_capacity():
    class LimitedAppend(list):
        def __init__(self):
            super().__init__([5])
            self.events = []

        def step(self, name):
            self.events.append(name)
            if list.__len__(self) == 4:
                raise MemoryError(name)
            self.append(self)

        def __bool__(self):
            self.step("truth")
            return True

        def __len__(self):
            self.step("size")
            return 7

    def expect_full(name, call, *args):
        try:
            call(*args)
        except MemoryError as error:
            assert error.args == (name,)
        else:
            raise AssertionError("expected the callback to reject a fifth entry")

    # The Python callbacks impose the four-entry bound themselves.
    # The first failure occurs after the truth callback mutated the row.
    target = LimitedAppend()
    initial = sys.getrefcount(target)
    assert lib.client_guarded_length(target) == 7
    assert target.events == ["truth", "size"]
    assert list.__len__(target) == 3 and sys.getrefcount(target) == initial + 2
    expect_full("size", lib.client_guarded_length, target)
    assert target.events == ["truth", "size"] * 2
    assert list.__len__(target) == 4 and sys.getrefcount(target) == initial + 3
    expect_full("truth", lib.client_guarded_length, target)
    assert target.events == ["truth", "size"] * 2 + ["truth"]
    assert sys.getrefcount(target) == initial + 3
    target.clear()
    assert sys.getrefcount(target) == initial

    # One aliased input, two independent returned references and three
    # list edges survive the last, failed choice.
    for choose in (lib.client_object_or, lib.client_object_and):
        target = LimitedAppend()
        initial = sys.getrefcount(target)
        first = choose(target, target)
        try:
            assert first == id(target) and sys.getrefcount(target) == initial + 2
            assert lib.client_length(target) == 7
            second = choose(target, target)
            try:
                assert second == first and sys.getrefcount(target) == initial + 5
                expect_full("truth", choose, target, target)
                assert target.events == ["truth", "size", "truth", "truth"]
                assert sys.getrefcount(target) == initial + 5
                target.clear()
                assert sys.getrefcount(target) == initial + 2
            finally:
                decref(second)
        finally:
            decref(first)
        assert sys.getrefcount(target) == initial


check_guarded_capacity()


# The callee is fetched before the argument runs. Give the expression
# its own namespace so neither mutation touches this test's builtins.
def _length_expression(switch):
    return len(switch())


def check_length_rebinding():
    builtins = {"len": len}
    namespace = {"__builtins__": builtins}
    run = FunctionType(_length_expression.__code__, namespace)
    instance = Box()
    calls = []

    def switch():
        calls.append("switch")
        namespace["len"] = lambda x: x
        return instance

    assert run(switch) == 7
    assert run(switch) is instance

    del namespace["len"]
    builtins["len"] = lambda x: x
    assert run(switch) is instance

    del namespace["len"]
    del builtins["len"]
    try:
        run(switch)
    except NameError as error:
        assert error.name == "len"
    else:
        raise AssertionError("expected a failed lookup before switch()")
    assert calls == ["switch"] * 3


check_length_rebinding()


def check_mixed_truth_slots():
    class PositiveAppend(list):
        def __bool__(self):
            self.append(self)
            return True

        def __len__(self):
            raise AssertionError("truth should use the Boolean method")

    predicate = PositiveAppend([5])
    items = [predicate]
    empty = ()
    inherited = AppendBox([4])
    item_refs = sys.getrefcount(items)
    method_refs = sys.getrefcount(inherited)
    predicate_refs = sys.getrefcount(predicate)
    returned = []
    try:
        # List, tuple and subclass all use mapping length. The
        # subclass's appending sequence method must stay uncalled.
        returned.append(lib.client_object_or(items, empty))
        returned.append(lib.client_object_and(empty, inherited))
        returned.append(lib.client_object_or(inherited, predicate))
        assert lib.client_list_size(inherited) == 1 and list.__len__(predicate) == 1
        returned.append(lib.client_object_and(predicate, items))
        assert returned == [id(items), id(empty), id(inherited), id(items)]
        assert sys.getrefcount(items) == item_refs + 2
        assert sys.getrefcount(inherited) == method_refs + 1
        assert list.__len__(predicate) == 2 and predicate[1] is predicate
        assert sys.getrefcount(predicate) == predicate_refs + 1
    finally:
        for pointer in returned:
            decref(pointer)
        predicate.clear()
    assert sys.getrefcount(items) == item_refs
    assert sys.getrefcount(inherited) == method_refs
    assert sys.getrefcount(predicate) == predicate_refs


check_mixed_truth_slots()


def list_capacity(obj):
    # Read the allocation size without running any subclass slot.
    size = list.__sizeof__(obj) - list.__sizeof__(type(obj)())
    return size // ctypes.sizeof(ctypes.c_void_p)


def check_spare_dispatch():
    # A first append on CPython allocates a four-pointer array.
    target = TruthBox()
    target.append(5)
    assert list_capacity(target) == 4
    initial = sys.getrefcount(target)
    first = lib.client_object_or(target, target)
    try:
        assert first == id(target) and list.__len__(target) == 2
        assert sys.getrefcount(target) == initial + 2
        second = lib.client_object_and(target, target)
        try:
            assert second == first and list.__len__(target) == 3
            assert sys.getrefcount(target) == initial + 4
            assert lib.client_guarded_length(target) == 0
            assert target == [5, target, target, target] and list_capacity(target) == 4
            assert sys.getrefcount(target) == initial + 5
            target.clear()
            assert sys.getrefcount(target) == initial + 2
        finally:
            decref(second)
    finally:
        decref(first)
    assert sys.getrefcount(target) == initial

    target = AppendBox()
    assert lib.client_guarded_length(target) == 0 and list_capacity(target) == 0
    target.append(5)
    initial = sys.getrefcount(target)
    target.append(target)
    target.append(target)
    assert list.__len__(target) == 3 and list_capacity(target) == 4
    assert lib.client_guarded_length(target) == 7
    assert target == [5, target, target, target] and list_capacity(target) == 4
    assert sys.getrefcount(target) == initial + 3
    target.clear()
    assert sys.getrefcount(target) == initial


check_spare_dispatch()


def check_resize_dispatch():
    # Each call starts with a full four-pointer array and forces
    # list_resize through the generated C slot.
    def full(cls):
        obj = cls([1, 2, 3, 4])
        assert list.__len__(obj) == list_capacity(obj) == 4
        return obj

    for cls, expected in ((TruthBox, 0), (AppendBox, 7)):
        target = full(cls)
        initial = sys.getrefcount(target)
        assert lib.client_guarded_length(target) == expected
        assert list_capacity(target) == 8
        assert list.__len__(target) == 5 and target[-1] is target
        assert sys.getrefcount(target) == initial + 1
        target.clear()
        assert sys.getrefcount(target) == initial

    choices = ((lib.client_object_or, True), (lib.client_object_and, False))
    for choose, use_other in choices:
        for alias in (True, False):
            target = full(TruthBox)
            other = target if alias else object()
            selected = other if use_other else target
            initial = sys.getrefcount(target)
            held = sys.getrefcount(selected)
            result = choose(target, other)
            try:
                assert result == id(selected)
                assert list_capacity(target) == 8
                assert target == [1, 2, 3, 4, target]
                assert sys.getrefcount(target) == initial + 1 + (selected is target)
                assert sys.getrefcount(selected) == held + 1 + (selected is target)
                target.clear()
                assert sys.getrefcount(selected) == held + 1
            finally:
                decref(result)
            assert sys.getrefcount(selected) == held
            assert sys.getrefcount(target) == initial


check_resize_dispatch()
