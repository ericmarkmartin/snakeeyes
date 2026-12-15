"""Mutable magic lookup and static cache tag storage."""

import ctypes as c
import importlib._bootstrap as bootstrap
import importlib.util
import sys
import types

lib = c.PyDLL(sys.argv[1])
number, tag = lib.client_number, lib.client_tag
compare, indicator = lib.client_compare, lib.client_indicator
inspect = lib.inspect_number
number.argtypes = tag.argtypes = indicator.argtypes = ()
number.restype = inspect.restype = c.c_long
tag.restype = indicator.restype = c.c_void_p
compare.argtypes = (c.c_char_p,)
compare.restype = c.c_int
inspect.argtypes = (c.POINTER(c.c_int),)


def both():
    raised = c.c_int()
    return inspect(c.byref(raised)), raised.value


def expect(exc):
    assert both() == (-1, 1)
    for fn in (number, indicator):
        try:
            fn()
        except exc:
            continue
        raise AssertionError(f"expected {exc.__name__}")


class Indexed:
    def __index__(self):
        return 42


class Exploding:
    @property
    def _RAW_MAGIC_NUMBER(self):
        raise LookupError


assert number() == int.from_bytes(importlib.util.MAGIC_NUMBER, "little") == 168627699
assert indicator() is None
saved_tag = sys.implementation.cache_tag
saved_ext = bootstrap._bootstrap_external
address = tag()
try:
    assert c.string_at(address) == saved_tag.encode() == b"cpython-313"
    sys.implementation.cache_tag = "changed"
    assert tag() == address and c.string_at(address) == b"cpython-313"
    assert compare(b"CPython-313") == 0
    assert compare(b"cpython-312") > 0
    assert compare(b"cpython-314") < 0

    del bootstrap._bootstrap_external
    expect(AttributeError)
    bootstrap._bootstrap_external = object()
    expect(AttributeError)
    bootstrap._bootstrap_external = Exploding()
    expect(LookupError)
    bootstrap._bootstrap_external = ext = types.SimpleNamespace(_RAW_MAGIC_NUMBER=-1)
    assert both() == (-1, 0) and indicator() is None
    ext._RAW_MAGIC_NUMBER = Indexed()
    assert number() == 42 and both() == (42, 0)
    ext._RAW_MAGIC_NUMBER = 1 << 80
    expect(OverflowError)
    ext._RAW_MAGIC_NUMBER = object()
    expect(TypeError)
finally:
    bootstrap._bootstrap_external = saved_ext
    sys.implementation.cache_tag = saved_tag
