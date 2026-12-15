"""Check nested grouping, ownership, errors and the visible callback order."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj = c.py_object


def function(name, *args):
    fn = getattr(lib, name)
    fn.argtypes, fn.restype = args, obj
    return fn


objects = function("client_objects", c.c_char_p, obj, obj)
moves = function("inspect_moves", obj)
mixed = function("client_mixed", c.c_char_p, obj, c.c_int, c.c_char_p, c.c_ssize_t)
copied = function("inspect_mixed", obj, c.c_int, c.c_char_p, c.c_ssize_t)
order = function("inspect_order", c.c_int, c.c_int, obj, obj, obj, c.POINTER(c.c_int))

x = object()
y = object()
before = sys.getrefcount(x)
for fmt, expected in (
    (b"[OO]", [x, y]),
    (b"([O]O)", ([x], y)),
    (b"[O]O", ([x], y)),
    (b"{OO}", {x: y}),
    (b"[{}(O)[S]]", [{}, (x,), [y]]),
    (b"{O([]{}O)}", {x: ([], {}, y)}),
):
    assert objects(fmt, x, y) == expected
del expected
assert sys.getrefcount(x) == before
alias = moves(x)
assert alias[0] is alias[1] is x and sys.getrefcount(x) == before + 2
del alias
assert sys.getrefcount(x) == before

data = b"x\0y"
for n in (-2**31, -1, 0, 2**31 - 1):
    assert mixed(b"{O[is#]}", x, n, data, 3) == {x: [n, "x\0y"]}
    assert mixed(b"(O[iy#])", x, n, data, 3) == (x, [n, data])
    assert mixed(b"[Oi(s#)]", x, n, data, -1) == [x, n, ("x",)]
    assert mixed(b"Oi{s#()}", x, n, None, 2) == (x, n, {None: ()})
    a, b = copied(x, n, data, 3)
    assert a == b == {x: [n, "x\0y"]} and a is not b and a[x] is not b[x]
    del a, b
try:
    mixed(b"{O[is#]}", x, 3, b"\xff", 1)
except UnicodeDecodeError:
    pass
else:
    raise AssertionError("a grouped UTF-8 error was lost")
assert sys.getrefcount(x) == before

first = LookupError("first")
second = ArithmeticError("second")


def observe(which, failures):
    log = (c.c_int * 8)()
    error = order(which, failures, first, second, [], log)
    return error, [i for i in log if i]


for which in range(4):
    error, log = observe(which, 3)
    assert error is first and log == [1, 2, 3, 4, -4, -1], (error, log)
    error, log = observe(which, 1)
    # In the nested case the active inner suffix holds only result 3.
    expected = [1, 2, 3, -3, 4, -4, -1] if which == 3 else [1, 2, 3, 4, -4, -3, -1]
    assert error is first and log == expected, (which, error, log)

# A nested group drops its own prefix before the outer cleanup starts.
error, log = observe(3, 2)
assert error is second and log == [1, 2, 3, -2, 4, -4, -1], (error, log)
# An odd dictionary still runs all converters in the bad group.
error, log = observe(4, 3)
assert type(error) is SystemError and log == [1, 2, 3, -1, 4, -4], (error, log)
# The failing assignment uses a real unhashable list key.
error, log = observe(5, 2)
assert type(error) is TypeError and log == [1, 2, 3, 4, -4, -2], (error, log)

objects.argtypes = c.c_char_p, obj, c.c_void_p
try:
    objects(b"[ON]", x, None)
except SystemError:
    pass
else:
    raise AssertionError("a null element should fail")
assert sys.getrefcount(x) == before
