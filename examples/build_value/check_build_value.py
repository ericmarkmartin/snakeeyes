"""Check the limited-API clients and observers against the pinned runtime."""
import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
obj = c.py_object


def function(name, *types):
    f = getattr(lib, name)
    f.restype, f.argtypes = obj, types
    return f


empty = function("client_empty", c.c_char_p)
single = function("client_one", c.c_char_p, obj)
pair = function("client_two", c.c_char_p, obj, obj)
move = function("inspect_move", obj)
mixed = function("inspect_pair", obj, obj)
alias = function("inspect_alias", obj)
saved = function("inspect_saved", obj)
copy = function("inspect_copy", obj, obj)
x, y = object(), object()

assert empty(b"") is None
assert empty(b"()") == ()
assert single(b"O", x) is x
assert single(b" \tS,:", x) is x
assert single(b" ( S, ) :", x) == (x,)
assert pair(b" S : O ", x, x) == (x, x)
assert pair(b" (S:\tS,) ", x, y) == (x, y)
assert empty(b" ,:\t ") is None
assert empty(b" (,\t: ) ") == ()
assert single(b"(O)", None) == (None,)
assert pair(b"OO", x, y) == pair(b"(OO)", x, y) == (x, y)
assert copy(x, y) == ((x, y), (x, y))
err = LookupError("pending")
assert saved(err) is err

before = sys.getrefcount(x)
value = move(x)
assert value is x and sys.getrefcount(x) == before + 1
del value
value = mixed(x, x)
assert value == (x, x) and sys.getrefcount(x) == before + 2
del value
value = alias(x)
assert value == (x, x) and sys.getrefcount(x) == before + 2
del value
assert sys.getrefcount(x) == before

# A C null pointer differs from the Python None object.
single.argtypes = c.c_char_p, c.c_void_p
for mode in (b"O", b"S", b"N"):
    try:
        single(mode, None)
    except SystemError as exc:
        assert "NULL object" in str(exc)
    else:
        raise AssertionError(mode)

wide = function("inspect_long_long", c.c_longlong)
octet = function("inspect_octet", c.c_int)
for n in (-2**63, -1, 0, 2**63 - 1):
    assert wide(n) == (n, n)
assert octet(-1) == (b"\xff", b"\xff")

text = function("inspect_string", c.c_char_p, c.c_ssize_t)
assert text(None, 81) == (None, None)
assert text(b"a\0b", 3) == ("a\0b", "a\0b")
assert text(b"a\0b", -3) == ("a", "a")


def ownership_paths():
    class Item(list):
        def __iter__(self):
            raise AssertionError("object units must not iterate over the operand")

    item = Item()
    seen = weakref.ref(item)
    before = sys.getrefcount(item)
    for value in (mixed(item, item), alias(item), pair(b" S,O ", item, item)):
        assert value[0] is item is value[1]
    del value
    assert sys.getrefcount(item) == before

    repeated = copy(item, item)
    assert repeated[0] is not repeated[1]
    assert sys.getrefcount(item) == before + 4
    del repeated
    assert sys.getrefcount(item) == before

    transferred = alias(item)
    del item
    gc.collect()
    assert seen() is transferred[0] is transferred[1]
    del transferred
    gc.collect()
    assert seen() is None


ownership_paths()


null_copy = function("inspect_null_copy", obj, c.c_int)
for mode in range(3):
    pending = LookupError("saved", mode)
    before = sys.getrefcount(pending)
    assert null_copy(pending, mode) is pending
    assert sys.getrefcount(pending) == before
    fresh = null_copy(None, mode)
    assert type(fresh) is SystemError and "NULL object" in str(fresh)
    assert null_copy(fresh, mode) is fresh
