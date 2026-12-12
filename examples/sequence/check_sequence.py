"""Verify slot selection, conversion failures and concrete vs abstract slices."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, ptr, index = c.py_object, c.c_void_p, c.c_ssize_t


def bind(name, args, result=obj):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


concat = bind("concat", [obj, obj])
iconcat = bind("iconcat", [obj, obj])
repeat = bind("repeat", [obj, index])
irepeat = bind("irepeat", [obj, index])
fast = bind("fast", [obj, c.c_char_p])
new = bind("slice_new", [ptr] * 3)
concrete = bind("list_slice", [obj, index, index])
tuples = bind("tuple_slice", [obj, index, index])
abstract = bind("sequence_slice", [obj, index, index])
delete = bind("delete_slice", [obj, index, index], c.c_int)
assign = bind("set_slice", [obj, index, index, ptr], c.c_int)
splice = bind("list_set_slice", [obj, index, index, ptr], c.c_int)

xs = [1]
assert concat(xs, [2]) == [1, 2] and xs == [1]
assert iconcat(xs, [3]) is xs and xs == [1, 3]
assert repeat(xs, -5) == []
assert irepeat(xs, 2) is xs and xs == [1, 3, 1, 3]


class Numeric:
    def __add__(self, other):
        return "added"

    def __mul__(self, count):
        return count


class Seq(Numeric):
    def __getitem__(self, key):
        return key

    def __iadd__(self, other):
        return "in place"


assert concat(Seq(), Seq()) == "added"
assert iconcat(Seq(), Seq()) == "in place"
assert repeat(Seq(), -2) == -2
for fn, args in [(concat, (Seq(), Numeric())), (repeat, (Numeric(), 3))]:
    try:
        fn(*args)
    except TypeError:
        pass
    else:
        raise AssertionError("unexpected numeric fallback")

for x in ([1], (1,)):
    assert fast(x, b"message") is x
assert fast(iter(xs), b"message") == xs


def broken():
    yield 1
    raise TypeError("during iteration")


for x, message in [(42, "not iterable"), (broken(), "during iteration")]:
    try:
        fast(x, b"not iterable")
    except TypeError as error:
        assert str(error) == message
    else:
        raise AssertionError("expected conversion error")

assert new(None, None, None) == slice(None)
start, stop, step = object(), object(), 0
s = new(id(start), id(stop), id(step))
assert s.start is start and s.stop is stop and s.step == 0
assert abstract(Seq(), -3, -1) == slice(-3, -1)
pair = (1, 2)
assert tuples(pair, -1, sys.maxsize) is pair
assert tuples(pair, 3, 1) == ()
assert concrete(xs, -2, -1) == [] and abstract(xs, -2, -1) == [1]
assert delete(xs, -2, -1) == 0 and xs == [1, 3, 3]
ys = [8, 9]
assert assign(xs, -2, -1, id(ys)) == 0 and xs == [1, 8, 9, 3]
assert splice(xs, 1, 3, None) == 0 and xs == [1, 3]
assert splice(xs, 1, 1, id(xs)) == 0 and xs == [1, 1, 3, 3]


def mutate():
    xs[:] = [6]
    yield 7


source = mutate()
assert splice(xs, 2, 4, id(source)) == 0 and xs == [6, 7]
