"""Importer hooks, cached misses, re-entry and list mutation."""

import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
get = lib.client_get
get.argtypes = (c.py_object,)
get.restype = c.py_object
prime = lib.client_prime
prime.argtypes = (c.py_object,)
prime.restype = c.c_void_p

saved = sys.path_hooks, sys.path_importer_cache
events = []
path = object()
finder = object()


def decline(p):
    assert get(p) is None  # The provisional negative entry prevents recursion.
    events.append("declined")
    raise ModuleNotFoundError("skip")


def accept(p):
    events.append("accepted")
    return finder


def broken(p):
    raise ValueError("hook failed")


def grow(p):
    sys.path_hooks.append(accept)
    raise ImportError


def shrink(p):
    sys.path_hooks.clear()
    raise ImportError


def replace(p):
    sys.path_hooks[1] = accept
    raise ImportError


def change_cache(p):
    sys.path_importer_cache[p] = finder
    raise ImportError


def expect(exc, op):
    try:
        op(path)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


try:
    sys.path_importer_cache = cache = {}
    sys.path_hooks = [decline, accept, broken]
    assert get(path) is finder and cache[path] is finder
    assert prime(path) is None
    assert events == ["declined", "accepted"]

    cache.clear()
    sys.path_hooks = []
    assert prime(path) is None and cache[path] is None
    sys.path_hooks = [broken]
    assert get(path) is None
    cache.clear()
    expect(ValueError, prime)
    assert cache[path] is None

    cache.clear()
    sys.path_hooks = [grow]
    assert get(path) is None and cache[path] is None
    cache.clear()
    sys.path_hooks = [shrink, accept]
    expect(IndexError, get)
    cache.clear()
    sys.path_hooks = [replace, broken]
    assert get(path) is finder and events[-1] == "accepted"
    cache.clear()
    sys.path_hooks = [change_cache]
    assert get(path) is None and get(path) is finder

    sys.path_hooks = ()
    expect(RuntimeError, get)
    sys.path_hooks = []
    sys.path_importer_cache = []
    expect(RuntimeError, get)
    del sys.path_importer_cache
    expect(RuntimeError, get)

    class Unstable:
        count = 0

        def __hash__(self):
            self.count += 1
            if self.count == 3:
                raise LookupError("failed final cache write")
            return 17

    class Temporary:
        pass

    weak = []

    def make(p):
        tmp = Temporary()
        weak.append(weakref.ref(tmp))
        return tmp

    path = Unstable()
    sys.path_importer_cache = cache = {}
    sys.path_hooks = [make]
    expect(LookupError, get)
    gc.collect()
    assert cache[path] is None and weak[0]() is None
finally:
    sys.path_hooks, sys.path_importer_cache = saved
