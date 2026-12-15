"""Audit ordering, argument identity, re-entry, tracing and saved errors."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
empty = lib.client_empty
empty_tuple = lib.client_empty_tuple
emit = lib.client_tuple
single = lib.client_object
single.argtypes = (c.c_char_p, c.c_char_p, c.c_void_p)
inspect = lib.inspect_pending
empty.argtypes = empty_tuple.argtypes = (c.c_char_p,)
emit.argtypes = (c.c_char_p, c.c_void_p)
inspect.argtypes = (c.c_char_p, c.py_object, c.py_object, c.POINTER(c.c_int))
inspect.restype = c.py_object


def expect(exc, fn, *args):
    try:
        fn(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


assert single(b"snakeeyes.skip", b"O", None) == 0
assert empty(b"\xff") == empty_tuple(b"\xff") == 0
expect(TypeError, emit, b"snakeeyes.bad", id(None))
seen = []
traced = []
poisoned = False


def late(event, args):
    if event.startswith("snakeeyes."):
        seen.append(("late", event, args))


def first(event, args):
    global poisoned
    if event.startswith("snakeeyes."):
        seen.append(("first", event, args))
    if event == "snakeeyes.stop":
        raise PermissionError("hook refused")
    if event == "snakeeyes.grow":
        sys.addaudithook(late)
    if event in ("snakeeyes.poison", "snakeeyes.truth"):
        poisoned = event


class BrokenTruth:
    def __bool__(self):
        raise ArithmeticError("truth failed")


class Second:
    @property
    def __cantrace__(self):
        global poisoned
        if poisoned:
            why, poisoned = poisoned, False
            if why == "snakeeyes.truth":
                return BrokenTruth()
            raise LookupError("cannot trace")
        return True

    def __call__(self, event, args):
        if event.startswith("snakeeyes."):
            seen.append(("second", event, args))


class Arguments(tuple):
    pass


sys.addaudithook(first)
sys.addaudithook(Second())
payload = Arguments((object(), 2))
assert emit(b"snakeeyes.grow", id(payload)) == 0
assert [name for name, _, _ in seen] == ["first", "second", "late"]
assert all(args is payload for _, _, args in seen)
seen.clear()
assert single(b"snakeeyes.object", b"O", id(payload)) == 0
assert len(seen) == 3 and all(args is payload for _, _, args in seen)
seen.clear()
item = object()
assert single(b"snakeeyes.one", b"O", id(item)) == 0
assert len(seen) == 3 and all(args == (item,) for _, _, args in seen)
seen.clear()
expect(SystemError, single, b"snakeeyes.null", b"O", None)
assert seen == []
for fn in (empty, empty_tuple):
    assert fn(b"snakeeyes.empty") == 0
assert seen[:3] == seen[3:] and seen[0] == ("first", "snakeeyes.empty", ())
seen.clear()
expect(UnicodeDecodeError, empty, b"\xff")
expect(TypeError, emit, b"snakeeyes.bad", id(None))
assert seen == []
expect(LookupError, empty, b"snakeeyes.poison")
assert seen == [("first", "snakeeyes.poison", ())]

seen.clear()
expect(ArithmeticError, empty, b"snakeeyes.truth")
assert seen == [("first", "snakeeyes.truth", ())]

saved = ValueError("old")
status = c.c_int()
assert inspect(b"snakeeyes.good", payload, saved, c.byref(status)) is saved and status.value == 0
seen.clear()
err = inspect(b"snakeeyes.stop", payload, saved, c.byref(status))
assert type(err) is PermissionError and status.value == -1
assert seen == [("first", "snakeeyes.stop", payload)]


def trace(frame, event, arg):
    if event == "call":
        traced.append(frame.f_code)
    return trace


sys.settrace(trace)
try:
    assert empty(b"snakeeyes.traced") == 0
finally:
    sys.settrace(None)
assert Second.__call__.__code__ in traced
assert first.__code__ not in traced and late.__code__ not in traced
