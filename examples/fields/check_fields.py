"""Check reference transfer and visible field contents during finalization."""
import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
obj = c.py_object
address = c.c_void_p


def bind(name, argtypes, restype):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = argtypes
    fn.restype = restype
    return fn


name = bind("exception_name", [obj], c.c_char_p)
get_args = bind("args", [obj], address)
get_trace = bind("trace", [obj], address)
get_cause = bind("cause", [obj], address)
get_context = bind("context", [obj], address)
set_args = bind("set_args", [obj, obj], None)
set_trace = bind("set_trace", [obj, obj], c.c_int)
set_cause = bind("set_cause", [obj, address], None)
set_context = bind("set_context", [obj, address], None)
clear_context = bind("clear_context", [obj], None)
protected_clear = bind("protected_clear", [obj], None)
context_to_cause = bind("context_to_cause", [obj], None)
lib.inspect_delete_trace.argtypes = [obj]
lib.inspect_delete_trace.restype = c.c_int
lib.inspect_pending.argtypes = [obj, obj]
lib.inspect_pending.restype = c.c_int
lib.inspect_context_assignment.argtypes = [obj, obj]
lib.inspect_context_assignment.restype = c.c_int
lib.inspect_protected_clear.argtypes = [obj, obj]
lib.inspect_protected_clear.restype = c.c_int
incref = c.pythonapi.Py_IncRef
decref = c.pythonapi.Py_DecRef
for fn in (incref, decref):
    fn.argtypes = [address]
    fn.restype = None


def get_strong(fn, exc, expected):
    before = sys.getrefcount(expected)
    ptr = fn(exc)
    assert ptr == id(expected) and sys.getrefcount(expected) == before + 1
    decref(ptr)
    assert sys.getrefcount(expected) == before


def give(fn, exc, value):
    incref(id(value))
    fn(exc, id(value))


class Hidden(Exception):
    @property
    def args(self):
        raise AssertionError("unexpected Python-level args access")


assert name(ValueError) == b"ValueError"
assert name(Hidden) == b"Hidden"
Hidden.__name__ = "Renamed"
assert name(Hidden) == b"Renamed"
exc = Hidden("message")
values = (1, "two")
before = sys.getrefcount(values)
set_args(exc, values)
assert sys.getrefcount(values) == before + 1
get_strong(get_args, exc, values)
set_args(exc, ())
assert sys.getrefcount(values) == before

assert get_trace(exc) is None
try:
    raise RuntimeError()
except RuntimeError as error:
    trace = error.__traceback__
before = sys.getrefcount(trace)
assert set_trace(exc, trace) == 0 and sys.getrefcount(trace) == before + 1
get_strong(get_trace, exc, trace)
for bad in (c.py_object(), 1):
    try:
        set_trace(exc, bad)
    except TypeError:
        assert exc.__traceback__ is trace
    else:
        raise AssertionError("traceback setter accepted deletion or a non-traceback")
assert lib.inspect_delete_trace(exc) == 1 and exc.__traceback__ is trace
assert set_trace(exc, None) == 0
assert get_trace(exc) is None and sys.getrefcount(trace) == before

assert get_cause(exc) is None and get_context(exc) is None
assert not exc.__suppress_context__
context_to_cause(exc)
assert get_cause(exc) is None and exc.__suppress_context__
give(set_cause, exc, None)
ptr = get_cause(exc)
assert ptr == id(None)
decref(ptr)
set_cause(exc, None)
assert get_cause(exc) is None and exc.__suppress_context__

exc = RuntimeError()
inner = KeyError("inner")
before = sys.getrefcount(inner)
give(set_context, exc, inner)
assert sys.getrefcount(inner) == before + 1 and not exc.__suppress_context__
get_strong(get_context, exc, inner)
context_to_cause(exc)
assert exc.__cause__ is exc.__context__ is inner and exc.__suppress_context__
assert lib.inspect_pending(exc, OverflowError()) == 1
assert sys.getrefcount(inner) == before + 2
get_strong(get_cause, exc, inner)
set_context(exc, None)
assert get_context(exc) is None and sys.getrefcount(inner) == before + 1
set_cause(exc, None)
assert get_cause(exc) is None and sys.getrefcount(inner) == before

# The finalizer sees the new cause, then changes it again before the C call returns.
events = []
other = ValueError("from finalizer")


class Old(Exception):
    def __del__(self):
        events.append((exc.__cause__ is inner, exc.__suppress_context__))
        exc.__cause__ = other


give(set_cause, exc, Old())
exc.__suppress_context__ = False
give(set_context, exc, inner)
context_to_cause(exc)
assert events == [(True, True)] and exc.__cause__ is other
set_context(exc, None)
assert sys.getrefcount(inner) == before


class Link(Exception):
    pass


def check_context_reentry():
    owner = Link("owner")
    target = Link("new")
    seen = []

    class Previous(Exception):
        def __del__(self):
            # This nested C call must see the installed link. The
            # getter reference remains live after the nested clear.
            p = get_context(owner)
            try:
                seen.append(p == id(target))
                set_context(owner, None)
                seen.append(owner.__context__ is None)
            finally:
                if p:
                    decref(p)

    count = sys.getrefcount(target)
    give(set_context, owner, Previous())
    assert lib.inspect_context_assignment(owner, target) == 1
    assert seen == [True, True] and get_context(owner) is None
    assert sys.getrefcount(target) == count

    give(set_context, owner, target)
    set_context(owner, get_context(owner))
    assert sys.getrefcount(target) == count + 1
    get_strong(get_context, owner, target)
    set_context(owner, None)
    assert sys.getrefcount(target) == count


def check_context_cycle():
    owner = Link("self")
    witness = weakref.ref(owner)
    count = sys.getrefcount(owner)
    give(set_context, owner, owner)
    assert lib.inspect_context_assignment(owner, owner) == 1
    assert sys.getrefcount(owner) == count + 1
    set_context(owner, get_context(owner))
    get_strong(get_context, owner, owner)
    del owner
    gc.collect()
    assert witness() is None


def with_traceback(owner):
    try:
        raise Link("context")
    except Link as error:
        # The traceback's frame keeps its owner argument alive.
        return error


def check_traceback_cycle():
    owner = Link("owner")
    context = with_traceback(owner)
    left, right = weakref.ref(owner), weakref.ref(context)
    give(set_context, owner, context)
    retained = get_context(owner)
    assert retained == id(context)
    del owner, context
    gc.collect()
    assert left() is not None and right() is not None
    decref(retained)
    gc.collect()
    assert left() is None and right() is None


def check_clear_context():
    owner = Link("owner")
    pending = Link("pending")
    replacement = Link("installed by release")
    events = []

    class Reenter(Exception):
        def __del__(self):
            # The getter kept self alive until the setter had returned.
            events.append(owner.__context__ is None)
            give(set_context, owner, replacement)

    for clear in (clear_context, protected_clear):
        clear(owner)
        give(set_context, owner, Reenter())
        clear(owner)
        assert events == [True] and owner.__context__ is replacement
        events.clear()
        clear(owner)
        assert owner.__context__ is None

    count = sys.getrefcount(pending)
    give(set_context, owner, pending)
    assert lib.inspect_protected_clear(owner, pending) == 1
    assert owner.__context__ is None and sys.getrefcount(pending) == count
    give(set_context, owner, Reenter())
    assert lib.inspect_protected_clear(owner, pending) == 1
    assert events == [True] and owner.__context__ is replacement
    assert sys.getrefcount(pending) == count
    clear_context(owner)


check_clear_context()
check_context_reentry()
check_context_cycle()
check_traceback_cycle()



def check_cause_reentry():
    owner = Link("owner")
    target = Link("context and raised exception")
    seen = []

    class PreviousCause(Exception):
        def __del__(self):
            held = get_cause(owner)
            try:
                seen.append((held == id(target), owner.__suppress_context__))
                set_cause(owner, None)
                seen.append((owner.__cause__ is None, owner.__suppress_context__))
            finally:
                if held:
                    decref(held)

    count = sys.getrefcount(target)
    give(set_context, owner, target)
    give(set_cause, owner, PreviousCause())
    owner.__suppress_context__ = False
    assert lib.inspect_pending(owner, target) == 1
    assert seen == [(True, True), (True, True)]
    assert owner.__cause__ is None and owner.__context__ is target
    assert owner.__suppress_context__ and sys.getrefcount(target) == count + 1

    # Both links now alias the target. Assigning the cause back and
    # clearing just one link must preserve the other occurrence.
    context_to_cause(owner)
    set_cause(owner, get_cause(owner))
    assert sys.getrefcount(target) == count + 2
    set_context(owner, None)
    assert owner.__cause__ is target and sys.getrefcount(target) == count + 1
    set_cause(owner, None)
    assert owner.__suppress_context__ and sys.getrefcount(target) == count


check_cause_reentry()


lib.inspect_finalizer_type.argtypes = [obj]
lib.inspect_finalizer_type.restype = obj
lib.inspect_finalize_pending.argtypes = [obj, obj]
lib.inspect_finalize_pending.restype = c.c_int


def check_finalize_slot():
    final = lib.inspect_finalizer_type(Link)
    pending = Link("pending and context")
    before = sys.getrefcount(pending)
    assert lib.inspect_finalize_pending(final, pending) == 1
    assert sys.getrefcount(pending) == before

    # tp_finalize runs while weak references are still valid. A last
    # reference released by the nested clear can rescue this owner.
    rescued = []
    events = []
    owner = final()
    ref = weakref.ref(owner)

    class Rescue(Link):
        def __del__(self):
            active = ref()
            if active is None:
                events.append("weak reference cleared")
            else:
                events.append((active.__context__ is None, gc.is_finalized(active)))
                rescued.append(active)

    give(set_context, owner, Rescue())
    del owner
    assert events == [(True, False)] and len(rescued) == 1
    owner = rescued.pop()
    assert owner is ref() and gc.is_finalized(owner)

    # The marked object skips its finalizer on the second drop. The
    # ordinary deallocator clears weak references before the context.
    give(set_context, owner, Rescue())
    del owner
    assert ref() is None and not rescued
    assert events == [(True, False), "weak reference cleared"]


check_finalize_slot()


def trace_holding(payload):
    # The traceback owns this frame and its argument.
    try:
        raise RuntimeError()
    except RuntimeError as raised:
        return raised.__traceback__


def check_trace_retention():
    owner = Link()
    payload = Link()
    watch = weakref.ref(payload)
    tb = trace_holding(payload)
    del payload
    before = sys.getrefcount(tb)
    assert set_trace(owner, tb) == 0
    assert set_trace(owner, tb) == 0
    assert sys.getrefcount(tb) == before + 1
    for arg, message in (
        (obj(), "__traceback__ may not be deleted"),
        (owner.args, "__traceback__ must be a traceback or None"),
    ):
        try:
            set_trace(owner, arg)
        except TypeError as failure:
            assert str(failure) == message
        else:
            raise AssertionError("bad traceback input was accepted")
        assert owner.__traceback__ is tb and sys.getrefcount(tb) == before + 1
    assert set_trace(owner, None) == 0
    assert owner.__traceback__ is None and sys.getrefcount(tb) == before
    gc.collect()
    assert watch() is not None
    del tb
    gc.collect()
    assert watch() is None


def check_frame_reentry(keep_frame):
    owner = Link()
    target = trace_holding(None)
    seen = []

    class ClearOnRelease:
        def __del__(self):
            held = get_trace(owner)
            try:
                seen.append(held == id(target))
                seen.append(set_trace(owner, None))
            finally:
                if held:
                    decref(held)

    before = sys.getrefcount(target)
    previous = trace_holding(ClearOnRelease())
    if keep_frame:
        frame = previous.tb_frame
    assert set_trace(owner, previous) == 0
    del previous
    assert not seen
    assert set_trace(owner, target) == 0
    if keep_frame:
        # The old traceback is gone, but its frame argument still lives.
        assert not seen and owner.__traceback__ is target
        assert sys.getrefcount(target) == before + 1
        del frame
    assert seen == [True, 0] and owner.__traceback__ is None
    assert sys.getrefcount(target) == before


check_trace_retention()
check_frame_reentry(False)
check_frame_reentry(True)


def check_args_reentry(copies, keep_tuple):
    owner = Link()
    target = (object(),)
    spare = (object(),)
    owner.spare = spare
    seen = []

    class ReplaceOnRelease:
        def __del__(self):
            held = get_args(owner)
            try:
                seen.append(held == id(target))
                set_args(owner, owner.spare)
                seen.append(owner.args is spare)
            finally:
                if held:
                    decref(held)

    count = sys.getrefcount(target)
    backup_count = sys.getrefcount(spare)
    set_args(owner, (ReplaceOnRelease(),) * copies)
    assert not seen
    old = get_args(owner) if keep_tuple else None
    set_args(owner, target)
    if keep_tuple:
        # The getter delays disposal of the old tuple and its elements.
        assert old and not seen and owner.args is target
        assert sys.getrefcount(target) == count + 1
        decref(old)
    assert seen == [True, True]
    assert owner.args is spare and sys.getrefcount(target) == count
    assert sys.getrefcount(spare) == backup_count + 1
    set_args(owner, spare)
    get_strong(get_args, owner, spare)
    assert sys.getrefcount(spare) == backup_count + 1
    set_args(owner, ())
    assert sys.getrefcount(spare) == backup_count


for copies in (1, 2):
    check_args_reentry(copies, False)
    check_args_reentry(copies, True)


def check_trace_restore(clear):
    # A raw PyObject* avoids adding a Python reference across the clear.
    restore = lib["client_set_trace"]
    restore.argtypes = [obj, address]
    restore.restype = c.c_int
    owner = Link()
    payload = Link()
    watch = weakref.ref(payload)
    assert set_trace(owner, trace_holding(payload)) == 0
    del payload
    held = get_trace(owner)
    assert held
    try:
        if clear:
            assert set_trace(owner, None) == 0
            assert get_trace(owner) is None
            gc.collect()
            assert watch() is not None
        assert restore(owner, held) == 0
    finally:
        decref(held)
    assert id(owner.__traceback__) == held and watch() is not None
    assert set_trace(owner, None) == 0
    gc.collect()
    assert watch() is None


check_trace_restore(False)
check_trace_restore(True)
