"""Valid registrations run in embed.c. Test the fatal phase guard separately."""

import signal
import subprocess
import sys

child = """
import ctypes as c
import resource
import sys

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
lib = c.PyDLL(sys.argv[1])
initializer = c.PYFUNCTYPE(c.c_void_p)
lib.client_append.argtypes = (c.c_char_p, initializer)
lib.client_append(b"_snakeeyes_inittab", initializer(lambda: None))
"""
proc = subprocess.run(
    [sys.executable, "-c", child, sys.argv[1]],
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    check=False,
)
assert proc.returncode == -signal.SIGABRT, proc.stderr
assert b"PyImport_AppendInittab() may not be called after Py_Initialize()" in proc.stderr
