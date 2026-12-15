"""Storage projections, method dispatch, iteration and reentrant clear."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
for name in ("dict_keys", "dict_values", "dict_items", "dict_copy", "dict_clear", "clear_keys",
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
