"""Exercise mixed nested calls and compare stack and tuple cleanup."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj = c.py_object


def function(name, *args):
    fn = getattr(lib, name)
    fn.argtypes, fn.restype = args, obj
    return fn


args = (c.c_char_p, obj, c.c_int, c.c_char_p, c.c_ssize_t)
mixed = function("client_mixed", obj, *args)
named = function("client_named", obj, c.c_char_p, *args)
six = function("client_six", obj, c.c_char_p, *[obj] * 6)
order = function("inspect_order", c.c_int, c.c_int, c.POINTER(c.c_int))


def capture(*arguments):
    return arguments


class Target:
    @property
    def record(self):
        return capture

    not_a_method = 4


x = object()
target = Target()
baseline = sys.getrefcount(x)
for fmt, expected in (
    (b"Ois#", (x, 42, "a\0b")),
    (b"(Ois#)", (x, 42, "a\0b")),
    (b"[Ois#]", ([x, 42, "a\0b"],)),
    (b"O(iy#)", (x, (42, b"a\0b"))),
    (b"{O[is#]}", ({x: [42, "a\0b"]},)),
):
    assert mixed(capture, fmt, x, 42, b"a\0b", 3) == expected
    assert named(target, b"record", fmt, x, 42, b"a\0b", 3) == expected
del expected
assert sys.getrefcount(x) == baseline
for fmt in (b"OOOOOO", b"(OOOOOO)"):
    result = six(capture, fmt, *([x] * 6))
    assert result == (x,) * 6 and sys.getrefcount(x) == baseline + 6
    del result
assert six(capture, b"[OOOOOO]", *([x] * 6)) == ([x] * 6,)
assert sys.getrefcount(x) == baseline

# Failed lookup and noncallability precede decoding of the bad byte.
for method, exc in ((b"missing", AttributeError), (b"not_a_method", TypeError),
                    (b"record", UnicodeDecodeError)):
    try:
        named(target, method, b"Ois#", x, 0, b"\xff", 1)
    except exc:
        pass
    else:
        raise AssertionError(method)


def observe(which, failures, exc, expected):
    log = (c.c_int * 8)()
    err = order(which, failures, log)
    events = [x for x in log if x]
    assert type(err) is exc and events == expected, (which, failures, err, events)


for failures in range(16):
    observe(2, failures, AttributeError, [])
    observe(3, failures, TypeError, [])
    prefix, suffix, calls = [], [], []
    first = None
    for i in range(1, 5):
        calls.append(i)
        if failures & (1 << (i - 1)):
            first = first or i
        elif first:
            suffix.insert(0, -i)
        else:
            prefix.append(-i)
    error = TypeError if not first else ArithmeticError if first == 4 else LookupError
    for route in (0, 4):
        observe(route, failures, error, calls + suffix + prefix)
    observe(1, failures, error, calls + suffix + prefix[::-1])
assert sys.getrefcount(x) == baseline
