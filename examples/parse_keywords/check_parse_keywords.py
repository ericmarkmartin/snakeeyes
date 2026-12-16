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


# A keyword comparison can run after earlier object outputs have been
# written. Only read the raw words below. An earlier borrow may be stale.
def changing_keywords(mode):
    import weakref

    events = []
    args = (x,)
    table = (text * 4)(b"x", b"y", b"z", None)
    slots = [ptr(id(marker)) for _ in range(3)]
    kw = {}

    class Earlier:
        def __del__(self):
            events.append("release y")

    class Key(str):
        __hash__ = str.__hash__

        def __eq__(self, other):
            if not str.__eq__(self, other):
                return False
            events.append("compare " + other)
            # The positional and earlier named writes are visible.
            assert slots[0].value == id(x)
            assert slots[1].value == (id(marker) if mode == "grow" else earlier)
            if mode == "grow":
                kw["z"] = z
            elif mode in ("remove", "raise"):
                del kw["y"]
                assert ref() is None
                if mode == "raise":
                    raise LookupError("z")
            elif mode in ("duplicate", "extra"):
                kw["x"] = x
                if mode == "duplicate":
                    return False
            return True

    if mode == "grow":
        kw[Key("y")] = y
    else:
        kw["y"] = Earlier()
        earlier = id(kw["y"])
        ref = weakref.ref(kw["y"])
        kw[Key("z")] = z

    try:
        code = triple(id(args), id(kw), b"O|OO", table, *slots)
    except LookupError as error:
        assert mode == "raise" and error.args == ("z",)
    except TypeError as error:
        assert mode == "duplicate" and "and position" in str(error)
    else:
        assert mode in ("grow", "remove", "extra") and code == 1

    if mode == "grow":
        assert events == ["compare y"] and kw["z"] is z
        assert [slot.value for slot in slots] == [id(x), id(y), id(marker)]
    else:
        if mode in ("remove", "raise"):
            assert events == ["compare z", "release y"] and ref() is None
        else:
            assert events == ["compare z"] and kw["x"] is x
        last = id(marker) if mode in ("duplicate", "raise") else id(z)
        assert [slot.value for slot in slots] == [id(x), earlier, last]


for mode in ("grow", "remove", "raise", "duplicate", "extra"):
    changing_keywords(mode)


def non_string_match(fn):
    class Alias:
        def __hash__(self):
            return hash("y")

        def __eq__(self, other):
            return other == "y"

    # The sole lookup consumes the saved keyword count. CPython never
    # reaches the leftover check that would reject a non-string key.
    attempt(fn, (x,), {Alias(): y}, "OO", xy, None, (x, y))


non_string_match(pair)
non_string_match(cursor)

# An independent owner keeps the second output usable. The successful
# client promotes it only after the last comparison has removed the key.
promote_second = load("client_keyword_ref", 3)
promote_second.restype = ptr
decref = c.pythonapi.Py_DecRef
decref.argtypes = (ptr,)
decref.restype = None


def retained_keyword(fail):
    import weakref

    class Value:
        pass

    class RemoveEarlier(str):
        __hash__ = str.__hash__

        def __eq__(self, other):
            if not str.__eq__(self, other):
                return False
            assert slots[1].value == ident
            del kw["y"]
            assert ref() is not None
            if fail:
                raise LookupError(other)
            return True

    args = (x,)
    keeper = Value()
    ident, ref = id(keeper), weakref.ref(keeper)
    kw = {"y": keeper, RemoveEarlier("z"): z}
    table = (text * 4)(b"x", b"y", b"z", None)
    slots = [ptr(id(marker)) for _ in range(3)]
    try:
        result = promote_second(id(args), id(kw), b"OO|O", table, *slots)
    except LookupError as error:
        assert fail and error.args == ("z",)
    else:
        assert not fail and result == ident

    assert "y" not in kw
    assert [v.value for v in slots] == [id(x), ident, id(marker if fail else z)]
    del keeper
    if not fail:
        assert ref() is not None
        decref(result)
    assert ref() is None


retained_keyword(False)
retained_keyword(True)
