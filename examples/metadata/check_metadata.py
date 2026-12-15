"""Check static strings and path snapshots, including a fresh process."""
import ctypes as c
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

library = Path(sys.argv[1]).resolve()
lib = c.PyDLL(str(library))


def bind(name, result=c.c_void_p, *args):
    fn = getattr(lib, "client_" + name)
    fn.restype = result
    fn.argtypes = args
    return fn


def constant(name):
    getter = bind(name)
    p = getter()
    assert p and p == getter()
    return c.string_at(p)


build = constant("build")
compiler = constant("compiler")
version = constant("version")
assert version == sys.version.encode()
assert len(version) < 300
assert b"(" + build[:80] + b") " + compiler[:80] in version
assert constant("copyright") == sys.copyright.encode()
assert constant("platform") == sys.platform.encode()
assert bind("version_initial", c.c_ubyte)() == ord("3")
compare_platform = bind("compare_platform", c.c_int, c.c_char_p)
assert compare_platform(sys.platform.upper().encode()) == 0
assert compare_platform(b"") == sys.platform.lower().encode()[0]


def path(name):
    getter = bind(name)
    p = getter()
    assert p == getter()
    return c.wstring_at(p) if p else None


assert path("prefix") == sys.base_prefix
assert path("exec_prefix") == sys.base_exec_prefix
assert path("program_full_path") == sys.executable
assert path("program_name")
assert path("home") == os.environ.get("PYTHONHOME")
assert bind("prefix_initial", c.c_wchar)() == (sys.base_prefix or "\0")[0]
original = path("path")
assert isinstance(original, str)
sys.path.append("snakeeyes-change")
try:
    assert path("path") == original
finally:
    sys.path.pop()

with tempfile.TemporaryDirectory() as tmp:
    flags = subprocess.check_output(["python3-config", "--embed", "--ldflags"], text=True)
    test = Path(tmp) / "preinit"
    subprocess.run(["cc", "-std=c11", str(Path(__file__).with_name("preinit.c")),
                    str(library), *shlex.split(flags), "-o", str(test)], check=True)
    subprocess.run([str(test)], check=True)
