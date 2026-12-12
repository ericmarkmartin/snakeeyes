"""Storage projections, method dispatch, iteration and reentrant clear."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for name in ("dict_keys", "dict_values", "dict_items", "dict_copy", "dict_clear",
             "mapping_keys", "mapping_values", "mapping_items", "dict_new",
             "list_tuple", "sequence_tuple", "sequence_list"):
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


class CustomList(list):
    def __iter__(self):
        return iter([9])


xs = CustomList([3, 4])
assert lib.client_list_tuple(xs) == (3, 4)
assert lib.client_sequence_tuple(xs) == (9,)
assert lib.client_sequence_list(xs) == [9]
pair = (object(), object())
assert lib.client_sequence_tuple(pair) is pair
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
