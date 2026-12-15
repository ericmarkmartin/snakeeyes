"""Check CPython's audit argument construction and its exception boundary."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
empty = lib.client_no_values
empty.argtypes = (c.c_char_p, c.c_char_p)
mixed = lib.client_mixed
mixed.argtypes = (c.c_char_p, c.c_char_p, c.py_object, c.c_int, c.c_char_p, c.c_ssize_t)
inspect = lib.inspect_event
inspect.argtypes = (c.c_char_p, c.c_char_p, c.py_object, c.py_object, c.py_object)
inspect.restype = c.py_object

saved = LookupError("already pending")
blocked = PermissionError("denied")
rejected = ValueError("could not convert")
shadowed = TypeError("second converter refused")
event = b"snakeeyes.plan"
calls = []
seen = []


def refuse():
    calls.append("refused")
    raise rejected


def later():
    calls.append("later")
    raise shadowed


# With no listeners, even invalid UTF-8 and guaranteed failures are skipped.
assert inspect(event, b"O&S&", saved, refuse, later) == (0, saved, 0, 0, 0)
assert inspect(event, b"O&", None, refuse, None) == (0, None, 0, 0, 0)
assert mixed(event, b"Ois#", saved, -3, b"\xff", 1) == 0
assert not calls


def hook(name, args):
    if name.startswith("snakeeyes."):
        seen.append((name, args))
    if name == "snakeeyes.block":
        raise blocked


sys.addaudithook(hook)

for fmt, args in [(b"", ()), (b"()", ()), (b"[()]", ([()],)), (b"({})", ({},))]:
    assert empty(event, fmt) == 0
    assert seen.pop() == ("snakeeyes.plan", args)

item = object()
data = "a\0\u00e9".encode()
for fmt, args in [
    (b"Ois#", (item, -3, "a\0\u00e9")),
    (b"(Oi)s#", ((item, -3), "a\0\u00e9")),
    (b"[Ois#]", ([item, -3, "a\0\u00e9"],)),
    (b"{Oi}s#", ({item: -3}, "a\0\u00e9")),
]:
    assert mixed(event, fmt, item, -3, data, len(data)) == 0
    assert seen.pop() == ("snakeeyes.plan", args)

try:
    mixed(event, b"Ois#", item, -3, b"\xff", 1)
except UnicodeDecodeError:
    pass
else:
    raise AssertionError("active audit ignored invalid UTF-8")
assert not seen


class Tuple(tuple):
    def __len__(self):
        raise AssertionError("tuple test dispatched to __len__")


for obj in ((), (item,), Tuple([item]), [item], item):
    for prior in (saved, None):
        status, current, a, b, pending = inspect(event, b"O&", prior, lambda: obj, None)
        assert (status, a, b, pending) == (0, 1, 0, 0)
        assert current is prior
        name, args = seen.pop()
        assert name == "snakeeyes.plan"
        if isinstance(obj, tuple):
            assert args is obj
        else:
            assert len(args) == 1 and args[0] is obj

# O& returns the tuple itself. Parentheses add an outer tuple.
inner = (item,)
assert inspect(event, b"(O&)", saved, lambda: inner, None) == (0, saved, 1, 0, 0)
assert seen.pop()[1][0] is inner
assert inspect(event, b"[O&]S&", saved, lambda: item, lambda: inner) == (0, saved, 1, 1, 0)
assert seen.pop()[1] == ([item], inner)

# A failed builder still consumes the remaining converters. The second
# exception is discarded before the first one is reinstalled.
assert inspect(event, b"O&O&", saved, refuse, later) == (-1, rejected, 1, 1, 0)
assert calls == ["refused", "later"]
assert not seen


class Temporary:
    def __del__(self):
        calls.append("released")


assert inspect(event, b"[O&O&]", saved, refuse, Temporary) == (-1, rejected, 1, 1, 0)
assert calls[-2:] == ["refused", "released"]
assert not seen
assert inspect(b"snakeeyes.block", b"O&", saved, lambda: inner, None) == (-1, blocked, 1, 0, 0)
assert seen.pop() == ("snakeeyes.block", inner)


def recursive():
    assert empty(b"snakeeyes.inner", b"()") == 0
    return item


assert inspect(event, b"O&", saved, recursive, None) == (0, saved, 1, 0, 0)
assert seen == [("snakeeyes.inner", ()), ("snakeeyes.plan", (item,))]
seen.clear()


def install():
    sys.addaudithook(lambda name, args: seen.append(("late", args)) if name == "snakeeyes.plan" else None)
    return inner


assert inspect(event, b"O&", saved, install, None) == (0, saved, 1, 0, 0)
assert seen == [("snakeeyes.plan", inner), ("late", inner)]
