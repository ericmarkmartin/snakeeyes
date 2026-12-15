"""Check key deletion using the same two workers across a refresh."""

from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, addressof, c_int, c_void_p
from sys import argv
from threading import get_ident


lib = CDLL(argv[1])


def bind(name, result, *args):
    call = getattr(lib, f"client_{name}")
    call.argtypes = args
    call.restype = result
    return call


alloc = bind("alloc", c_void_p)
free = bind("free", None, c_void_p)
is_created = bind("is_created", c_int, c_void_p)
create = bind("create", c_int, c_void_p)
delete = bind("delete", None, c_void_p)
store = bind("set", c_int, c_void_p, c_void_p)
get = bind("get", c_void_p, c_void_p)
put = bind("put", c_void_p, c_void_p, c_void_p)
refresh = bind("refresh", c_int, c_void_p)

first, second = c_int(10), c_int(20)
key = alloc()
assert key and is_created(key) == 0
delete(key)
assert is_created(key) == 0
assert create(key) == 0 and is_created(key) == 1
assert get(key) is None
assert put(key, addressof(first)) == addressof(first)
assert create(key) == 0 and get(key) == addressof(first)

with ThreadPoolExecutor(max_workers=1) as pool:
    def other(call, *args):
        return pool.submit(call, *args).result(timeout=5)

    worker = other(get_ident)
    assert worker != get_ident() and other(get, key) is None
    assert other(store, key, addressof(second)) == 0
    assert other(get, key) == addressof(second) and get(key) == addressof(first)
    assert refresh(key) == 0
    assert other(get_ident) == worker
    assert get(key) is None and other(get, key) is None

assert store(key, addressof(first)) == 0
assert put(key, None) is None and get(key) is None
delete(key)
delete(key)
assert is_created(key) == 0
assert refresh(key) == 0
assert store(key, addressof(second)) == 0
free(key)
free(None)
assert (first.value, second.value) == (10, 20)
