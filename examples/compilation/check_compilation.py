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
deny_signature = False
rejected = RuntimeError("audit rejected compilation")


def hook(event, args):
    if event == "compile" and args[1] == "audit-test":
        events.append(args[0])
        if args[0] == b"denied()" or (deny_signature and args[0] == b"(int) -> str"):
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

# The same bytes supply source and filename. The code keeps the decoded name.
shared = c.create_string_buffer(b"1")
code = compile_string(shared, shared, expression)
assert shared.raw == b"1\x00"
shared.value = b"2"
assert code.co_filename == "1" and eval(code, {}) == 1
assert compile_string(b"1", b"\xff", expression).co_filename == os.fsdecode(b"\xff")

# An invalid start bypasses audit. Signature parsing can fail before
# the unsupported-mode error, and an audit rejection preempts both.
events.clear()
for mode, source, expected in [
    (-1, b"1", ValueError),
    (signature, b"(int) -> ", SyntaxError),
    (signature, b"(int) -> str", RuntimeError),
    (module, b"return", SyntaxError),
    (expression, b"x =", SyntaxError),
]:
    try:
        compile_string(source, b"audit-test", mode)
    except expected as error:
        assert error is not rejected
    else:
        raise AssertionError("expected a compilation exception")
assert events == [b"(int) -> ", b"(int) -> str", b"return", b"x ="]
deny_signature = True
try:
    compile_string(b"(int) -> str", b"audit-test", signature)
except RuntimeError as error:
    assert error is rejected
else:
    raise AssertionError("expected the audit hook's exception")
finally:
    deny_signature = False
assert events[-1] == b"(int) -> str"

# The expression can return the very code object the client releases.
def current():
    return sys._getframe(1).f_code


result = run(b"current()", b"code-alias", {"current": current})
alias = weakref.ref(result)
gc.collect()
assert alias() is result and result.co_filename == "code-alias"
del result
gc.collect()
assert alias() is None


# A traceback keeps the code alive even though the temporary was
# released under a pending exception. Dropping the error releases it.
def failed_execution():
    try:
        run(b"1/0", b"body-error", {})
    except ZeroDivisionError as problem:
        return problem
    raise AssertionError("expected a body error")


problem = failed_execution()
trace = problem.__traceback__
while trace.tb_next is not None:
    trace = trace.tb_next
assert trace.tb_frame.f_code.co_filename == "body-error"
observed = weakref.ref(trace.tb_frame.f_code)
del trace
gc.collect()
assert observed() is not None
del problem
gc.collect()
assert observed() is None


# An audit hook can replace builtins before the evaluator starts.
class Marker:
    pass


def evict():
    del namespace["__builtins__"]


def install(event, args):
    if event == "compile" and args[1] == "inject":
        builtins = types.ModuleType("installed")
        builtins.marker = Marker()
        observations.append(weakref.ref(builtins.marker))
        namespace["__builtins__"] = builtins


observations = []
namespace = {"evict": evict}
sys.addaudithook(install)
answer = run(b"(evict(), marker)[1]", b"inject", namespace)
assert "__builtins__" not in namespace
assert len(observations) == 1 and observations[0]() is answer
del answer
gc.collect()
assert observations[0]() is None
