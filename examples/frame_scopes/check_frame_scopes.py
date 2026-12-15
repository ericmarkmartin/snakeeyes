"""Exercise direct scopes, proxy snapshots and the borrowed locals cache."""

import builtins
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])


def bind(name, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = c.py_object
    return f


get_builtins = bind("inspect_builtins")
get_globals = bind("inspect_globals")
get_locals = bind("inspect_locals")
get_frame = bind("inspect_frame")
frame_builtins = bind("client_frame_builtins")
frame_globals = bind("client_frame_globals")
frame_locals = bind("client_frame_locals")
hold_globals = bind("client_hold_globals")
current_code = bind("client_current_code")
pending = bind("inspect_pending", c.py_object)

assert frame_builtins() is get_builtins() is vars(builtins)
assert frame_globals() is get_globals() is hold_globals() is globals()
assert get_locals() is frame_locals() is locals()
assert get_frame() is sys._getframe()
assert current_code() is sys._getframe().f_code
error = ValueError("pending")
assert pending(error) is error


class Mapping(dict):
    pass


local = Mapping()
custom = {"__builtins__": {}, "f": frame_builtins, "g": frame_globals,
          "l": frame_locals, "b": get_builtins, "h": get_globals, "k": get_locals}
exec("got = f(), g(), l(), b(), h(), k()", custom, local)
f, g, l, b, h, k = local["got"]
assert f is b is custom["__builtins__"]
assert g is h is custom
assert l is k is local


def optimized():
    assert current_code() is optimized.__code__
    assert get_frame() is sys._getframe()
    assert frame_globals() is get_globals() is hold_globals() is globals()
    val = "old"
    removed = 123
    old = frame_locals()
    cached = get_locals()
    assert old is not cached and old["val"] == cached["val"] == val
    cached["extra"] = 321
    val = "new"
    del removed
    fresh = frame_locals()
    assert fresh is not old and fresh is not cached
    assert old["val"] == "old" and fresh["val"] == "new"
    assert "extra" not in fresh and "removed" not in fresh
    assert get_locals() is cached
    assert cached["val"] == "new"
    assert cached["removed"] == 123 and cached["extra"] == 321


optimized()
