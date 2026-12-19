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
replace = lib.client_replace_args
replace.argtypes = (c.py_object, c.py_object)
replace.restype = None
decref = c.pythonapi.Py_DecRef
decref.argtypes = (c.c_void_p,)
decref.restype = None


class Owner(Exception):
    pass


def install_replacing(owner, value, spare, copies, c_callback=False):
    owner.spare = spare
    seen = []

    class ReplaceOnDrop:
        def __del__(self):
            seen.append(owner.args is value)
            if c_callback:
                replace(owner, owner.spare)
            else:
                owner.args = owner.spare
            seen.append(owner.args is spare)

    owner.args = (ReplaceOnDrop(),) * copies
    return seen


def check_reentry(call, copies, retain, c_callback):
    owner = Owner()
    value = (object(),)
    spare = (object(),)
    seen = install_replacing(owner, value, spare, copies, c_callback)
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


def check_alias_reentry(call, copies):
    owner = Owner()
    value = (object(),)
    spare = (object(),)
    seen = install_replacing(owner, value, spare, copies)
    old = owner.args
    n = sys.getrefcount(old)
    issued = call(owner, old)
    try:
        assert issued == id(old) and owner.args is old
        assert sys.getrefcount(old) == n + 1
        del old
        owner.args = value
        # Only the client's answer still protects the old tuple.
        assert owner.args is value and not seen
    finally:
        if issued:
            decref(issued)
    assert seen == [True, True] and owner.args is spare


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
        check_alias_reentry(client, copies)
        for retain in (False, True):
            for c_callback in (False, True):
                check_reentry(client, copies, retain, c_callback)
    check_alias(client)


class Rescued(Exception):
    def __del__(self):
        owner = self.owner
        self.seen.append((owner.args is self.value, gc.is_finalized(self)))
        owner.args = owner.spare
        owner.__context__ = self


def check_rescue(call, copies, clear):
    owner = Owner()
    value = (object(),)
    spare = (object(),)
    owner.spare = spare
    seen = []
    payload = Rescued()
    payload.owner = owner
    payload.value = value
    payload.spare = spare
    payload.seen = seen
    owner.args = (payload,) * copies
    del payload
    issued = call(owner, value)
    try:
        assert issued == id(value if call is before else spare)
        assert owner.args is spare and owner.__context__.owner is owner
        assert seen == [(True, False)] and gc.is_finalized(owner.__context__)
        saved = weakref.ref(owner.__context__)
        source = weakref.ref(owner)
    finally:
        if issued:
            decref(issued)
    gc.collect()
    assert saved() is owner.__context__ and gc.is_finalized(saved())
    if clear:
        owner.__context__ = None
        assert saved() is None and source() is owner
    del owner
    gc.collect()
    assert saved() is None and source() is None
    assert seen == [(True, False)]


for client in (before, after):
    for copies in (1, 2):
        for clear in (False, True):
            check_rescue(client, copies, clear)


def check_cyclic_rescue(call):
    owner = Owner()
    value = (object(),)
    spare = (object(),)
    owner.spare = spare
    seen = []
    payload = Rescued()
    payload.owner = owner
    payload.value = value
    payload.spare = spare
    payload.seen = seen
    payload.loop = payload
    owner.args = (payload,)
    del payload
    enabled = gc.isenabled()
    gc.disable()
    try:
        issued = call(owner, value)
        try:
            # A self-edge defers the callback to cyclic collection.
            assert not seen and owner.args is value and owner.__context__ is None
            assert issued == id(value)
        finally:
            if issued:
                decref(issued)
        gc.collect()
        assert seen == [(True, True)]
        assert owner.args is spare and gc.is_finalized(owner.__context__)
        saved = weakref.ref(owner.__context__)
        owner.__context__ = None
        gc.collect()
        assert saved() is None and seen == [(True, True)]
    finally:
        if enabled:
            gc.enable()


for client in (before, after):
    check_cyclic_rescue(client)
