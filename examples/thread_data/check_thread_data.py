"""Check dictionary borrowing and the strong references returned by frame access."""
import ctypes
import sys

lib = ctypes.PyDLL(sys.argv[1])
detached = ctypes.CDLL(sys.argv[1])
ptr = ctypes.c_void_p


def entry(library, name, result=ptr, *args):
    fn = getattr(library, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


state = entry(ctypes.pythonapi, "PyThreadState_Get")()
interp = entry(ctypes.pythonapi, "PyInterpreterState_Get")()
drop = entry(lib, "drop_owned", None, ptr)
thread_dict = entry(lib, "client_thread_dict")
interpreter_dict = entry(lib, "client_interpreter_dict", ptr, ptr)
keep = entry(lib, "client_keep_dict")
current_frame = entry(lib, "client_current_frame")
read_frame = entry(lib, "client_frame", ptr, ptr)

local = ctypes.cast(thread_dict(), ctypes.py_object).value
shared = ctypes.cast(interpreter_dict(interp), ctypes.py_object).value
assert type(local) is dict and type(shared) is dict and local is not shared
before = sys.getrefcount(local), sys.getrefcount(shared)
assert thread_dict() == id(local)
assert interpreter_dict(interp) == id(shared)
assert entry(detached, "client_thread_dict")() is None
assert (sys.getrefcount(local), sys.getrefcount(shared)) == before
kept = keep()
try:
    assert kept == id(local) and sys.getrefcount(local) == before[0] + 1
finally:
    drop(kept)
assert sys.getrefcount(local) == before[0]

frame = sys._getframe()
count = sys.getrefcount(frame)
for call, args in [(read_frame, (state,)), (current_frame, ())]:
    result = call(*args)
    try:
        assert result == id(frame) and sys.getrefcount(frame) == count + 1
    finally:
        drop(result)
    assert sys.getrefcount(frame) == count
assert entry(lib, "check_worker", ctypes.c_int)()
