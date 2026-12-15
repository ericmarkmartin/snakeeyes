"""Compile strings and run expressions through a Limited API client."""

import ctypes as c
import gc
import os
import sys
import types
import weakref

lib = c.PyDLL(sys.argv[1])
compile_string = lib.client_compile
compile_string.argtypes = c.c_char_p, c.c_char_p, c.c_int
compile_string.restype = c.py_object
run = lib.client_run
run.argtypes = c.c_char_p, c.c_char_p, c.py_object
run.restype = c.py_object
single, module, expression, signature = 256, 257, 258, 345

for mode, source in [(single, b"x = 1"), (module, b"x = 1\ny = 2"), (expression, b"x + 1")]:
    filename = b"test-\xff"
    code = compile_string(source, filename, mode)
    assert isinstance(code, types.CodeType)
    assert code.co_filename == os.fsdecode(filename)
    assert not code.co_argcount and not code.co_freevars

for mode, source, expected in [
    (expression, b"x =", SyntaxError),
    (signature, b"(int) -> str", RuntimeError),
    (signature, b"(int) -> ", SyntaxError),
    (-1, b"1", ValueError),
    (0, b"", ValueError),
]:
    try:
        compile_string(source, b"test", mode)
    except expected:
        pass
    else:
        raise AssertionError("unexpected compilation success")

assert run(b"x + 2", b"test", {"x": 40}) == 42
assert run(b"# coding: latin-1\n'\xe9'", b"test", {}) == "é"
assert run(b"99\x00ignored", b"test", {}) == 99
assert run(b"None", b"test", {}) is None

for source, expected in [(b"1/0", ZeroDivisionError), (b"1/", SyntaxError)]:
    try:
        run(source, b"test", {})
    except expected:
        pass
    else:
        raise AssertionError("execution error was lost")

# A code object is observable during the call. The wrapper must release its
# temporary strong reference before handing the expression's result back.
def remember():
    return weakref.ref(sys._getframe(1).f_code)


reference = run(b"remember()", b"test", {"remember": remember})
gc.collect()
assert reference() is None

events = []
rejected = RuntimeError("audit rejected compilation")


def hook(event, args):
    if event == "compile" and args[1] == "audit-test":
        events.append(args[0])
        if args[0] == b"denied()":
            raise rejected


sys.addaudithook(hook)
assert run(b"21 * 2", b"audit-test", {}) == 42
try:
    run(b"denied()", b"audit-test", {})
except RuntimeError as e:
    assert e is rejected
else:
    raise AssertionError("audit rejection was lost")
assert events == [b"21 * 2", b"denied()"]
