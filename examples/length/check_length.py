"""Exercise the C client and slot in a live CPython interpreter."""

import ctypes
import sys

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
