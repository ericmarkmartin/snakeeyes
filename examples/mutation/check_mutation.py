"""Mutation, callback effects, and aliasing through the Limited API."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
for name in ("attr_set", "item_set", "dict_set", "attr_delete", "item_delete",
             "dict_delete", "list_append", "list_reverse", "list_sort", "set_add",
             "set_discard", "set_contains", "dict_contains", "set_clear", "set_pop"):
    client = getattr(lib, "client_" + name)
    arity = 3 if name.endswith("_set") else 2
    if name in ("list_reverse", "list_sort", "set_clear", "set_pop"):
        arity = 1
    client.argtypes = [ctypes.py_object] * arity
    client.restype = ctypes.py_object if name == "set_pop" else ctypes.c_int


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
