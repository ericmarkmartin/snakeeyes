import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
ptr, text = c.c_void_p, c.c_char_p
marker = object()


def load(name, count):
    fn = getattr(lib, name)
    fn.argtypes = (ptr, ptr, text, c.POINTER(text)) + (c.POINTER(ptr),) * count
    fn.restype = c.c_int
    return fn


def attempt(fn, args, kw, fmt, names, error, expected, message=None):
    table = (text * (len(names) + 1))(*(s.encode() for s in names), None)
    slots = [ptr(id(marker)) for _ in names]
    try:
        value = fn(None if args is None else id(args), None if kw is None else id(kw),
                   fmt.encode(), table, *slots)
    except (TypeError, SystemError) as exc:
        assert type(exc) is error, (args, kw, fmt, names, error, exc)
        assert message is None or message in str(exc), exc
    else:
        assert error is None and value == 1, (args, kw, fmt, names, error, value)
    assert [v.value for v in slots] == list(map(id, expected)), (args, kw, fmt, names, expected)


pair = load("client_pair", 2)
cursor = load("inspect_pair", 2)
triple = load("client_triple", 3)
x, y, z = object(), object(), object()
xy = ("x", "y")
unchanged = (marker, marker)

for fn in (pair, cursor):
    attempt(fn, None, {}, "OO", xy, SystemError, unchanged)
    attempt(fn, (x,), [], "OO", xy, SystemError, unchanged)
    attempt(fn, [x], {}, "OO", xy, SystemError, unchanged)
    attempt(fn, (x,), {"x": y}, "OO", xy, TypeError, (x, marker), "missing required")
    attempt(fn, (x,), {"x": y}, "O|O", xy, TypeError, (x, marker), "and position")
    attempt(fn, (x,), {42: y}, "O|O", xy, TypeError, (x, marker), "must be strings")
    attempt(fn, (x,), {"snake🐍": y}, "OO:parse", ("", "snake🐍"), None, (x, y))
    attempt(fn, (), {"y": y}, "|OO", ("", "y"), None, (marker, y))
    attempt(fn, (), {"y": y}, "OO", ("", "y"), TypeError, unchanged)
    attempt(fn, (x, y), {}, "O|$O", xy, TypeError, (x, marker))
    attempt(fn, (x, y), {"x": z}, "O|O", xy, TypeError, unchanged)
    attempt(fn, (None,), None, "O|O", xy, None, (None, marker))

attempt(triple, (x,), {"z": z}, "O|OO", ("x", "y", "z"), None, (x, marker, z))
attempt(triple, (x,), {"z": z, "x": y}, "O|O$O", ("x", "y", "z"),
        TypeError, (x, marker, z), "and position")


# Exercise every placement of the two boundaries and positional-only names.
# Compare the bytes of every output on failure as well as on success.
def expected(args, kw, names, required, positional):
    values = [marker] * len(names)
    if len(args) + len(kw) > len(names):
        return TypeError, values
    unused = kw.copy()
    for i, name in enumerate(names):
        if i < len(args):
            if i == positional:
                return TypeError, values
            values[i] = args[i]
        elif name and name in unused:
            values[i] = unused.pop(name)
        elif i < required:
            return TypeError, values
    return (TypeError if unused else None), values


for fn, keys in ((pair, xy), (cursor, xy), (triple, ("x", "y", "z"))):
    n = len(keys)
    for positional in range(n + 1):
        for required in range(positional + 1):
            fmt = "O" * required + ("|" if required != n else "") + "O" * (positional - required)
            fmt += ("$" if positional != n else "") + "O" * (n - positional)
            for leading in range(positional + 1):
                names = ("",) * leading + keys[leading:]
                for nargs in range(n + 2):
                    args = (x, y, z, None)[:nargs]
                    for kw in ({}, {"x": z}, {"y": None}, {"z": x}, {"y": z, "x": x},
                               {"x": y, "z": z}, {"other": x}, {1: z}):
                        error, words = expected(args, kw, names, required, positional)
                        attempt(fn, args, kw, fmt, names, error, words)
