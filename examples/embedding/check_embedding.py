"""The running-interpreter paths preserve this interpreter and its main state."""

import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
lib.client_initialize.argtypes, lib.client_initialize.restype = (), None
lib.client_initialize_ex.argtypes, lib.client_initialize_ex.restype = (c.c_int,), None
modules = sys.modules
for initialize in (lambda: lib.client_initialize_ex(0), lib.client_initialize,
                   lambda: lib.client_initialize_ex(1)):
    initialize()
    assert lib.client_initialized() == 1 and lib.client_finalizing() == 0
    assert lib.client_probe() == 2 and modules is sys.modules
