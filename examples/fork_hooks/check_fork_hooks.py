"""Exercise both fork continuations in a dedicated single-threaded process."""

import os
import sys
from ctypes import PyDLL, c_int


lib = PyDLL(sys.argv[1])
fork = lib.inspect_fork
fork.argtypes = (c_int,)
fork.restype = c_int
fail = lib.inspect_failure
fail.argtypes = ()
fail.restype = c_int
events = []
added = False


def before_last():
    global added
    events.append("before_last")
    if not added:
        os.register_at_fork(before=lambda: events.append("extra"))
        added = True


def failing_hook():
    events.append("failure")
    raise RuntimeError("hook failed")


def unraisable(info):
    if info.object is failing_hook and info.exc_type is RuntimeError:
        events.append("reported")


sys.unraisablehook = unraisable
os.register_at_fork(before=lambda: events.append("before_first"),
                    after_in_parent=lambda: events.append("parent_first"),
                    after_in_child=lambda: events.append("child_first"))
os.register_at_fork(before=failing_hook)
os.register_at_fork(before=before_last,
                    after_in_parent=lambda: events.append("parent_last"),
                    after_in_child=lambda: events.append("child_last"))

before = ["before_last", "failure", "reported", "before_first"]
parent = ["parent_first", "parent_last"]
child = ["child_first", "child_last"]

# A failed host operation still takes the parent path. The new callback
# registered inside before_last is absent from that pass's snapshot.
assert fail() == -1
assert events == before + parent, events
before.insert(0, "extra")

for legacy in (0, 1):
    events.clear()
    pid = fork(legacy)
    if pid == 0:
        os._exit(0 if events == before + child else 91)
    assert pid > 0, pid
    waited, result = os.waitpid(pid, 0)
    assert waited == pid and os.waitstatus_to_exitcode(result) == 0
    assert events == before + parent, events
