"""Check the caller's strong result and the field left by a reentrant release."""
import ctypes as c
import gc
import sys
import weakref


lib = c.PyDLL(sys.argv[1])
before = lib.client_args_before_drop
after = lib.client_args_after_drop
for client in (before, after):
    client.argtypes = (c.py_object, c.py_object)
    client.restype = c.c_void_p
decref = c.pythonapi.Py_DecRef
decref.argtypes = (c.c_void_p,)
decref.restype = None


class Owner(Exception):
    pass


def check_reentry(call, copies, retain):
    owner = Owner()
    value = (object(),)
    spare = (object(),)
    owner.spare = spare
    seen = []

    class ReplaceOnDrop:
        def __del__(self):
            seen.append(owner.args is value)
            owner.args = owner.spare
            seen.append(owner.args is spare)

    owner.args = (ReplaceOnDrop(),) * copies
    if retain:
        extra = owner.args
    early = call is before or retain
    n = sys.getrefcount(value)
    m = sys.getrefcount(spare)
    issued = call(owner, value)
    try:
        if retain:
            assert not seen and owner.args is value
            assert sys.getrefcount(value) == n + 2
            del extra
        assert seen == [True, True] and owner.args is spare
        assert issued == id(value if early else spare)
        assert sys.getrefcount(value) == n + int(early)
        assert sys.getrefcount(spare) == m + 1 + int(not early)
        owner.args = ()
        assert sys.getrefcount(spare) == m + int(not early)
    finally:
        if issued:
            decref(issued)
    assert sys.getrefcount(value) == n and sys.getrefcount(spare) == m


class Payload:
    pass


def check_alias(call):
    owner = Owner()
    value = (Payload(),)
    owner.args = value
    watch = weakref.ref(value[0])
    n = sys.getrefcount(value)
    issued = call(owner, value)
    try:
        assert issued == id(value) and owner.args is value
        assert sys.getrefcount(value) == n + 1
        owner.args = ()
        del value
        gc.collect()
        assert watch() is not None
    finally:
        if issued:
            decref(issued)
    gc.collect()
    assert watch() is None


for client in (before, after):
    for copies in (1, 2):
        for retain in (False, True):
            check_reentry(client, copies, retain)
    check_alias(client)
