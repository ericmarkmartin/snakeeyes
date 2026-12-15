"""Strong item transfer and storage-relative indexing in a live interpreter."""
import ctypes
import sys
import weakref


lib = ctypes.PyDLL(sys.argv[1])
pop = lib.client_list_pop
pop.argtypes = [ctypes.py_object, ctypes.c_ssize_t]
pop.restype = ctypes.c_void_p
measure = lib.client_list_pop_length
measure.argtypes = pop.argtypes
measure.restype = ctypes.c_ssize_t
retry_pop = lib.client_retry_pop
retry_pop.argtypes = pop.argtypes
retry_pop.restype = pop.restype
retry_length = lib.client_retry_length
retry_length.argtypes = pop.argtypes
retry_length.restype = measure.restype
release = ctypes.pythonapi.Py_DecRef
release.argtypes = [ctypes.c_void_p]
release.restype = None


def check_miss(seq, index):
    before = list.copy(seq)
    try:
        pop(seq, index)
    except IndexError:
        assert seq == before
    else:
        raise AssertionError("invalid index succeeded")


class CustomList(list):
    def __len__(self):
        return 7

    def __getitem__(self, key):
        raise AssertionError("raw read called __getitem__")

    def __delitem__(self, key):
        raise AssertionError("raw deletion called __delitem__")


class Item:
    pass


first = Item()
last = Item()
items = CustomList([first, last])
assert len(items) == 7
check_miss(items, len(items) - 1)
check_miss(items, -3)
check_miss(items, -sys.maxsize - 1)
check_miss(items, sys.maxsize)
before = sys.getrefcount(last)
ptr = pop(items, -1)
assert ptr == id(last) and items == [first]
assert sys.getrefcount(last) == before
release(ptr)
assert sys.getrefcount(last) == before - 1

# Remove exactly one occurrence, including when the selected value is
# the receiver itself.
for index in (1, -2):
    items = [first, first]
    items.insert(1, items)
    before = sys.getrefcount(items)
    ptr = pop(items, index)
    assert ptr == id(items) and items == [first, first]
    assert sys.getrefcount(items) == before
    release(ptr)
    assert sys.getrefcount(items) == before - 1
    ptr = pop(items, -2)
    assert ptr == id(first) and items == [first]
    release(ptr)

# Three occupied positions in a four-pointer block. Both spellings
# select the middle cell, shifting the live suffix left by one.
for index in (1, -2):
    for aliases in (True, False):
        items = []
        target = items if aliases else []
        if not aliases:
            target.append(first)
        items.append(first)
        items.append(target)
        items.append(last)
        refs = sys.getrefcount(target)
        assert measure(items, index) == (2 if aliases else 1)
        assert items == [first, last]
        assert sys.getrefcount(target) == refs - 1
        if not aliases:
            assert target == [first]

    # No independent owner of the removed object. The read must
    # retain it before the splice can drop its last container edge.
    items = [first, Item(), last]
    watch = weakref.ref(items[1])
    ptr = pop(items, index)
    assert items == [first, last] and watch() is not None and ptr == id(watch())
    release(ptr)
    assert watch() is None

# The result is the final strong reference to this item.
items = [Item()]
watch = weakref.ref(items[0])
ptr = pop(items, 0)
assert items == [] and watch() is not None and ptr == id(watch())
release(ptr)
assert watch() is None
check_miss(items, -1)
check_miss(items, 0)


# The outer call dispatches __len__ on the selected item. For a self
# reference the old size has already been replaced by the shorter one.
for receiver, result in (([first, last], 2), (CustomList([first, last]), 7)):
    receiver.append(receiver)
    refs = sys.getrefcount(receiver)
    assert measure(receiver, -1) == result
    assert receiver == [first, last]
    assert sys.getrefcount(receiver) == refs - 1

nested = [first]
items = [first, nested, last]
refs = sys.getrefcount(nested)
assert measure(items, 1) == 1
assert items == [first, last] and sys.getrefcount(nested) == refs - 1
for i in (2, -3):
    try:
        measure(items, i)
    except IndexError:
        assert items == [first, last]
    else:
        raise AssertionError("missing element reached measurement")


class Broken:
    def __len__(self):
        assert items == [first]
        raise RuntimeError("length failed after removal")

    def __del__(self):
        items.append(last)


items = [first, Broken()]
watch = weakref.ref(items[-1])
try:
    measure(items, -1)
except RuntimeError as exc:
    assert exc.args == ("length failed after removal",)
else:
    raise AssertionError("measurement error suppressed")
# A Python traceback can still hold self until its exception is cleared.
assert watch() is None and items == [first, last]


# A class-selected length slot can recreate the just-removed edge.
# The equal initial and final contents conceal a genuine intermediate
# change, so capture what the callback sees before it mutates the list.
seen = []


class AppendOnLength(list):
    def __len__(self):
        seen.append(list.copy(self))
        self.append(self)
        return 7


items = AppendOnLength()
items.extend((first, last))
items.append(items)
refs = sys.getrefcount(items)
assert measure(items, -1) == 7
assert seen == [[first, last]]
assert list.__len__(items) == 3 and items[2] is items
assert sys.getrefcount(items) == refs
items.clear()


# An exception from the callback must preserve its prior mutation.
class AppendThenRaise(list):
    def __len__(self):
        assert list.copy(self) == [first, last]
        self.append(self)
        raise ValueError("after append")


items = AppendThenRaise([first, last])
items.append(items)
refs = sys.getrefcount(items)
try:
    measure(items, -1)
except ValueError as exc:
    assert exc.args == ("after append",)
else:
    raise AssertionError("mutation hid the slot error")
assert list.__len__(items) == 3 and items[2] is items
assert sys.getrefcount(items) == refs
items.clear()

# When the length fixture is supplied, use its actual generated C slot.
# Repeating the call exercises the same four-slot allocation each time.
if len(sys.argv) > 2:
    length = ctypes.PyDLL(sys.argv[2])
    length.make_append_box_type.argtypes = []
    length.make_append_box_type.restype = ctypes.py_object
    append_box = length.make_append_box_type()
    items = append_box()
    items.append(first)
    items.append(last)
    items.append(items)
    refs = sys.getrefcount(items)
    for _ in range(100):
        assert measure(items, -1) == 7
        assert list.__len__(items) == 3
        assert items[0] is first and items[1] is last and items[2] is items
        assert sys.getrefcount(items) == refs
    items.clear()


# A successful pop followed by a failing slot must leave the next
# item in place. Retrying the entire measured call would remove it.
class RejectMeasurement:
    def __init__(self):
        self.calls = 0

    def __len__(self):
        self.calls += 1
        raise MemoryError("after commit")


failed = RejectMeasurement()
items = [failed, [first, last]]
refs = sys.getrefcount(failed)
try:
    retry_length(items, 0)
except MemoryError as exc:
    assert exc.args == ("after commit",)
else:
    raise AssertionError("length failure after successful pop was retried")
assert items == [[first, last]] and failed.calls == 1
assert sys.getrefcount(failed) == refs - 1

# Transfer the only reference on a successful first attempt.
items = [first, Item(), last]
watch = weakref.ref(items[1])
ptr = retry_pop(items, -2)
assert ptr == id(watch()) and watch() is not None and items == [first, last]
release(ptr)
assert watch() is None
