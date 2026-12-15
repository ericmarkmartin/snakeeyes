"""Check spare-thread cleanup and observe raw interpreter allocation in isolation."""
import ctypes
import os
import subprocess
import sys

lib = ctypes.PyDLL(sys.argv[1])
ptr = ctypes.c_void_p


def entry(library, name, result, *args):
    fn = getattr(library, name)
    fn.argtypes = list(args)
    fn.restype = result
    return fn


if len(sys.argv) == 3:
    # A raw interpreter has not been initialized for teardown. Leave
    # this short-lived process directly, without running Py_Finalize.
    create = entry(lib, "client_new_interpreter", ptr)
    seen = []

    def observe(event, args):
        if event == "cpython.PyInterpreterState_New":
            seen.append(args)

    sys.addaudithook(observe)
    ok = False
    try:
        ok = bool(create()) and seen == [()]
    finally:
        os._exit(0 if ok else 1)

get = entry(ctypes.pythonapi, "PyThreadState_Get", ptr)
interp = entry(ctypes.pythonapi, "PyInterpreterState_Get", ptr)()
temporary = entry(lib, "client_temporary", ctypes.c_int, ptr)
cleanup = entry(lib, "check_cleanup", ctypes.c_int)

before = get()
assert temporary(interp) == 1
assert cleanup()
assert temporary(interp) == 1
assert get() == before
subprocess.run([sys.executable, __file__, sys.argv[1], "raw"], check=True, timeout=10)
