"""Observe callback effects and transferred references through both entry points."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
retain = lib.client_with_retain
retain.argtypes = c.c_char_p, c.py_object
retain.restype = c.py_object
convert = lib.inspect_convert
convert.argtypes = c.c_char_p, c.py_object, c.c_int, c.c_int, c.POINTER(c.c_int)
convert.restype = c.py_object


def check(fmt, item, copy, fail):
    calls = c.c_int(-1)
    try:
        value = convert(fmt, item, copy, fail, c.byref(calls))
    except LookupError as exc:
        assert fail and calls.value == fail
        assert exc.args[0] is item
    else:
        assert not fail and calls.value == 1 + copy
        if copy:
            assert len(value) == 2 and value[0] is value[1] is item
        else:
            assert value is item


for fmt in (b"O&", b"S&", b"N&"):
    item = object()
    before = sys.getrefcount(item)
    result = retain(fmt, item)
    assert result is item and sys.getrefcount(item) == before + 1
    del result
    for copy in (0, 1):
        for fail in range(2 + copy):
            check(fmt, item, copy, fail)
            assert sys.getrefcount(item) == before
