"""Frozen import tri-state handling, alias metadata and package setup."""

import _imp
import ctypes as c
import subprocess
import sys

lib = c.PyDLL(sys.argv[1])
frozen = lib.client_frozen
frozen.argtypes = (c.c_void_p,)
frozen.restype = c.c_int
frozen_bytes = lib.client_frozen_bytes
frozen_bytes.argtypes = (c.c_char_p,)
frozen_bytes.restype = c.c_int
load = lib.inspect_load
load.argtypes = (c.py_object, c.py_object)
load.restype = c.py_object
absent = object()

assert frozen(None) == 0
for name in [None, 42, "__hello__\0ignored", "\ud800", "_snakeeyes_no_such_frozen_module"]:
    assert frozen(id(name)) == 0
    assert load(name, absent) is absent
try:
    frozen_bytes(b"\xff")
except UnicodeDecodeError:
    pass
else:
    raise AssertionError("invalid UTF-8 byte name accepted")

if len(sys.argv) == 2:
    for mode in ["on", "off"]:
        subprocess.run([sys.executable, "-X", "frozen_modules=" + mode,
                        __file__, sys.argv[1], mode], check=True)
elif sys.argv[2] == "off":
    assert not _imp.is_frozen("__hello__")
    assert frozen_bytes(b"__hello__") == 0
    assert load("__hello__", absent) is absent
else:
    assert _imp.is_frozen("__hello__")
    assert frozen_bytes(b"__hello__") == 1
    hello = sys.modules["__hello__"]
    assert hello.__origname__ == "__hello__" and hello.initialized
    assert load("__hello__", absent) is hello
    alias = load("__hello_alias__", absent)
    assert alias is sys.modules["__hello_alias__"] and alias is not hello
    assert alias.__origname__ == "__hello__"
    package = load("__phello_alias__", absent)
    assert package.__path__ == [] and package.__origname__ == "__hello__"
    assert package.initialized
