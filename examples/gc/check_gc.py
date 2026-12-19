"""Use a GC-aware heap type to exercise the private lifecycle operations."""
import ctypes
import gc
import sys
import weakref

lib = ctypes.PyDLL(sys.argv[1])
obj = ctypes.py_object
integer = ctypes.c_int


def entry(name, result=integer, *args):
    fn = getattr(lib, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


enable = entry("client_enable")
disable = entry("client_disable")
enabled = entry("client_enabled")
collect = entry("client_collect", ctypes.c_ssize_t)
paused = entry("client_paused_collect")
tracked = entry("client_tracked", integer, obj)
finalized = entry("client_finalized", integer, obj)
track = entry("client_track", None, obj)
untrack = entry("client_untrack", None, obj)
freed = entry("freed_count")
preserved = entry("same_error_after_collect", integer, obj)

saved = gc.isenabled()
thresholds = gc.get_threshold()
try:
    # Disable threshold-triggered collections during the callback checks.
    gc.set_threshold(0)
    assert enabled() == saved
    assert disable() == saved and disable() == 0
    assert collect() == 0
    assert paused() == enabled() == 0
    assert preserved(ValueError("skipped"))
    assert enable() == 0 and enable() == 1
    assert paused() == enabled() == 1

    # Only explicitly collect this cycle. A recursive request observes
    # the active guard, even before the callback turns off the switch.
    gc.disable()
    events = []

    def during(phase, info):
        if phase == "start":
            events.append((phase, enabled(), collect()))
            disable()
        else:
            events.append((phase, info["collected"] + info["uncollectable"]))

    cycle = []
    cycle.append(cycle)
    del cycle
    gc.callbacks.append(during)
    try:
        enable()
        result = collect()
        assert result >= 1
        assert events == [("start", 1, 0), ("stop", result)]
        assert not enabled()
    finally:
        gc.callbacks.remove(during)

    # A callback error is unraisable. A pending exception survives the
    # collection and cannot become the callback's active exception.
    reports = []

    def broken(phase, info):
        if phase == "start":
            raise RuntimeError("collection callback")

    old_hook = sys.unraisablehook
    sys.unraisablehook = lambda record: reports.append(str(record.exc_value))
    gc.callbacks.append(broken)
    try:
        enable()
        assert preserved(LookupError("saved"))
        assert reports == ["collection callback"]
    finally:
        gc.callbacks.remove(broken)
        sys.unraisablehook = old_hook

    for value in (42, None, (), [], {}, {"ref": []}, object(), (1, [])):
        assert tracked(value) == gc.is_tracked(value)
        assert finalized(value) == gc.is_finalized(value)

    revived = []

    observed = []

    class Revive(Exception):
        def __del__(self):
            observed.append((tracked(self), finalized(self)))
            revived.append(self)

    for cyclic in (False, True):
        observed.clear()
        value = Revive()
        assert tracked(value) and not finalized(value)
        if cyclic:
            value.loop = value
        del value
        if cyclic:
            # Thresholds are zero. Only this explicit request enters GC.
            assert observed == [] and not revived
            collect()
        assert observed == [(1, int(cyclic))]
        assert len(revived) == 1
        saved = weakref.ref(revived[0])
        assert tracked(saved()) and finalized(saved())
        collect()
        assert saved() is revived[0] and tracked(saved()) and finalized(saved())
        revived.clear()
        if cyclic:
            assert saved() is not None
            collect()
        assert saved() is None and observed == [(1, int(cyclic))]

    GCExample = entry("make_gc_type", obj)()
    before = freed()
    item = GCExample()
    assert tracked(item)
    untrack(item)
    untrack(item)
    assert not tracked(item)
    track(item)
    assert tracked(item) and not finalized(item)
    del item
    assert freed() == before + 1
finally:
    gc.set_threshold(*thresholds)
    (gc.enable if saved else gc.disable)()
