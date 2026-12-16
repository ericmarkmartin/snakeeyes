"""Check current-state identity, detached intervals and handoff to a native worker."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
ptr = ctypes.c_void_p


def entry(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


get = entry("client_thread", ptr)
interp = entry("client_interpreter", ptr)
owner = entry("client_owner", ptr, ptr)
thread_id = entry("client_thread_id", ctypes.c_uint64, ptr)
interpreter_id = entry("client_interpreter_id", ctypes.c_int64, ptr)
current_id = entry("client_current_id", ctypes.c_uint64)
swap = entry("client_swap", ptr, ptr)
allow = entry("client_allow", ptr)
pairs = entry("check_pairs", ctypes.c_int)
handoff = entry("check_handoff", ctypes.c_int, ctypes.py_object)

state = get()
interpreter = interp()
assert state and interpreter
assert owner(state) == interpreter
assert interpreter_id(interpreter) == 0
# The pinned CPython body also reports a null interpreter explicitly.
# This is outside the portable known-interpreter contract.
try:
    interpreter_id(None)
except RuntimeError as error:
    assert error.args == ("no interpreter provided",)
else:
    raise AssertionError("expected the null interpreter diagnostic")
assert get() == state and interp() == interpreter
identifier = thread_id(state)
assert current_id() == identifier

entry("client_init_threads", None)()
assert get() == state
assert swap(state) == state
assert allow() == state
assert pairs()
error = LookupError("saved state")
before = sys.getrefcount(error)
assert handoff(error)
assert sys.getrefcount(error) == before
assert current_id() == identifier
assert get() == state and interp() == interpreter
