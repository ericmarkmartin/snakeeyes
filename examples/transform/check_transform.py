"""Compare the Limited API with Python text operations and observe re-entry."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, pointer, size = c.py_object, c.c_void_p, c.c_ssize_t


def bind(name, *args):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = obj
    return fn


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls as error:
        return error
    raise AssertionError((fn, args))


split = bind("split", obj, pointer, size)
rsplit = bind("rsplit", obj, pointer, size)
splitlines = bind("splitlines", obj, c.c_int)
partition = bind("partition", obj, obj)
rpartition = bind("rpartition", obj, obj)
replace = bind("replace", obj, obj, obj, size)
join = bind("join", pointer, obj)
percent = bind("format", obj, obj)
translate = bind("translate", obj, obj, c.c_char_p)
rejoin = bind("rejoin", obj, obj, size)

limits = (-sys.maxsize - 1, -1, 0, 1, 2, sys.maxsize)
samples = (
    "", "aaa", "::::ab::🐍::", "a\0b\0", "\ud800\ud800", "  a\tb  ",
    "\xa0\u2008\x1f\u3000", "\n\r\n\v\f\x1c\x1d\x1e\x1f\x85\u2028\u2029\r",
)
for s in samples:
    for flag in (0, 1, -1, 37):
        assert splitlines(s, flag) == s.splitlines(bool(flag))
    for limit in limits:
        assert split(s, None, limit) == s.split(None, limit)
        assert rsplit(s, None, limit) == s.rsplit(None, limit)
        assert replace(s, "", "🐍", limit) == s.replace("", "🐍", limit)
    for sep in ("aa", "::", "\0", "🐍", "\ud800", " "):
        assert partition(s, sep) == s.partition(sep)
        assert rpartition(s, sep) == s.rpartition(sep)
        for limit in limits:
            assert split(s, id(sep), limit) == s.split(sep, limit)
            assert rsplit(s, id(sep), limit) == s.rsplit(sep, limit)
            assert replace(s, sep, "=", limit) == s.replace(sep, "=", limit)
            assert rejoin(s, sep, limit) == s
    for fn in (split, rsplit):
        fails(ValueError, fn, s, id(""), 0)
        fails(TypeError, fn, s, id(None), -1)
    for fn in (partition, rpartition):
        fails(ValueError, fn, s, "")
    fails(ValueError, rejoin, s, "", -1)

# An unsplit source can be the only element and the final result. Neither
# the temporary list nor its reference to the input may escape.
original = "".join(["long", " enough", " to", " avoid", " interning"])
before = sys.getrefcount(original)
assert rejoin(original, ":", -1) is original
assert sys.getrefcount(original) == before
assert join(None, [original]) is original
assert join(None, ("a", "b")) == "a b"
assert join(None, []) == ""

events = []


def values():
    events.append("start")
    yield "a"
    yield "b"
    events.append("done")


assert join(id("!"), values()) == "a!b"
assert events == ["start", "done"]


def broken():
    yield 0
    raise RuntimeError("iteration precedes item validation")


fails(RuntimeError, join, None, broken())
fails(TypeError, join, None, ("a", 0))


class Show:
    def __str__(self):
        events.append("str")
        return "🐍"

    def __repr__(self):
        events.append("repr")
        return "é"


events.clear()
assert percent("%% %s %r %a", (Show(), Show(), Show())) == r"% 🐍 é \xe9"
assert events == ["str", "repr", "repr"]
assert percent("%s", original) == original
assert percent("%(key)04d", {"key": 7}) == "0007"
assert percent("%%", {}) == "%"
fails(TypeError, percent, "%s", ())
fails(TypeError, percent, "%%", 1)
fails(ValueError, percent, "%", ())

table = {ord("a"): None, ord("b"): "xy", ord("c"): ord("🐍")}
assert translate("aabcd", table, b"ignore") == "xy🐍d"
assert translate("aabcd", table, b"replace") == "\ufffd\ufffdxy🐍d"
err = fails(UnicodeTranslateError, translate, "daa", table, None)
assert (err.object, err.start, err.end) == ("daa", 1, 3)
assert translate("", table, b"unknown") == ""
fails(ValueError, translate, "a", {97: 0x110000}, None)
fails(TypeError, translate, "a", {97: object()}, None)


class Lookup:
    def __getitem__(self, key):
        if key == 97:
            raise IndexError(key)
        raise RuntimeError(key)


assert translate("a", Lookup(), None) == "a"
fails(RuntimeError, translate, "b", Lookup(), None)


def recover(exc):
    assert isinstance(exc, UnicodeTranslateError)
    events.append((exc.start, exc.end))
    return "?", exc.end


events.clear()
codecs.register_error("snakeeyes_transform", recover)
assert translate("aabada", table, b"snakeeyes_transform") == "?xy?d?"
assert events == [(0, 2), (3, 4), (5, 6)]
