"""Check the deprecated int-key API on the compatible pthread target."""

from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, addressof, c_int, c_void_p
from sys import argv


lib = CDLL(argv[1])


def bind(name, result, *args):
    call = getattr(lib, f"client_{name}")
    call.argtypes = args
    call.restype = result
    return call


create = bind("create", c_int)
delete = bind("delete", None, c_int)
store = bind("set", c_int, c_int, c_void_p)
get = bind("get", c_void_p, c_int)
clear = bind("clear", None, c_int)
clear_then_get = bind("clear_then_get", c_void_p, c_int)
reinit = bind("reinit", None)
probe = bind("probe", c_int)

assert probe() == 1
key = create()
assert key >= 0 and get(key) is None
a, b = c_int(1), c_int(2)
assert store(key, addressof(a)) == 0
assert store(key, addressof(b)) == 0
assert get(key) == addressof(b)
reinit()
assert get(key) == addressof(b)

with ThreadPoolExecutor(max_workers=1) as pool:
    def other(call, *args):
        return pool.submit(call, *args).result(timeout=5)

    assert other(get, key) is None
    assert other(store, key, addressof(a)) == 0
    assert other(get, key) == addressof(a)
    assert get(key) == addressof(b)
    assert other(clear_then_get, key) is None
    assert get(key) == addressof(b)
    clear(key)
    assert get(key) is None
    assert other(store, key, addressof(a)) == 0
    delete(key)
    key = create()
    assert key >= 0
    assert get(key) is None and other(get, key) is None
delete(key)
assert (a.value, b.value) == (1, 2)
