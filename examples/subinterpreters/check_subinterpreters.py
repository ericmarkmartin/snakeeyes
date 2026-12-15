"""Use a single-threaded process and return to Python only on the parent."""

import sys
from ctypes import PyDLL, c_void_p, pythonapi


current = pythonapi.PyThreadState_Get
current.argtypes = ()
current.restype = c_void_p
parent = current()
assert parent

visit = PyDLL(sys.argv[1]).client_roundtrip
visit.argtypes = ()
visit.restype = c_void_p

creates = []


def audit(event, arguments):
    if event == "cpython.PyInterpreterState_New":
        creates.append((current(), arguments))


sys.addaudithook(audit)
for count in (1, 2):
    assert visit() == parent
    assert current() == parent
    assert creates == [(parent, ())] * count, creates
