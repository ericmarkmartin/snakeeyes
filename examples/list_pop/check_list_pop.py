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
