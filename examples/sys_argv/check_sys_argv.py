"""Wide argv imports and the POSIX sys.path[0] rules."""

import ctypes as c
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

library = str(Path(sys.argv[1]).resolve())
lib = c.PyDLL(library)
default, explicit, reset = lib.client_set, lib.client_set_ex, lib.client_reset
default.argtypes = (c.c_int, c.POINTER(c.c_wchar_p))
explicit.argtypes = (*default.argtypes, c.c_int)
reset.argtypes = ()
default.restype = explicit.restype = reset.restype = None


def check(values, expected, flag=1):
    vector = (c.c_wchar_p * len(values))(*values)
    sys.path = ["old"]
    explicit(len(values), vector, flag)
    assert sys.argv == (values or [""]), sys.argv
    assert sys.path == ([] if expected is None else [expected]) + ["old"], sys.path
    assert vector[:] == values


saved = sys.argv, sys.path
try:
    check(["-c", "λ", "\U0001f40d", "\udcfe"], "")
    check(["-m", "mod"], os.getcwd(), -2)
    check(["-m", "mod"], None, 0)
    check(["missing/sub/file.py"], "missing/sub")
    check(["/unlikely_snakeeyes_missing"], "/")
    check([], "")

    with TemporaryDirectory() as d:
        folder = Path(d, "sub")
        folder.mkdir()
        script = folder / "main.py"
        script.touch()
        check([str(script)], str(folder))
        link = Path(d, "link")
        link.symlink_to("sub/main.py")
        check([str(link)], str(folder))
        link.unlink()
        link.symlink_to("sub/absent.py")
        check([str(link)], str(folder))
        old_dir = os.getcwd()
        try:
            removed = Path(d, "removed")
            removed.mkdir()
            os.chdir(removed)
            removed.rmdir()
            check(["-m"], None)
        finally:
            os.chdir(old_dir)

    sys.path = []
    default(4, None)
    assert sys.argv == [""] and sys.path == ([] if sys.flags.isolated else [""])
    explicit(-1, (c.c_wchar_p * 1)("ignored"), 0)
    assert sys.argv == [""]
    del sys.path
    explicit(0, None, 1)
    assert sys.argv == [""] and not hasattr(sys, "path")
    sys.path = marker = ["unchanged"]
    reset()
    assert sys.argv == [""] and sys.path is marker and marker == ["unchanged"]
finally:
    sys.argv, sys.path = saved

start = """
import ctypes as c
import resource
import sys
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
lib = c.PyDLL(sys.argv[1])
lib.client_set.restype = lib.client_set_ex.restype = None
"""
isolated = start + """
sys.path = []
lib.client_set(0, None)
assert sys.path == [] and sys.argv == [""]
lib.client_set_ex(0, None, 1)
assert sys.path == [""]
"""
subprocess.run([sys.executable, "-I", "-c", isolated, library], check=True)

fatal = start + """
sys.path = ()
lib.client_set_ex(0, None, 1)
"""
proc = subprocess.run(
    [sys.executable, "-c", fatal, library],
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
    check=False,
)
assert proc.returncode == -signal.SIGABRT, proc.stderr
assert b"can't prepend path0 to sys.path" in proc.stderr
