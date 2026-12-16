"""Execute and replace modules while checking cache and path effects."""

import builtins
import ctypes as c
import importlib._bootstrap_external as external
import os
import sys
import types

lib = c.PyDLL(sys.argv[1])


def bind(name, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = c.py_object
    return f


obj, raw, nullable = c.py_object, c.c_char_p, c.c_void_p
execute = bind("client_exec", raw, obj)
execute_ex = bind("client_exec_ex", raw, obj, raw)
paths = bind("client_exec_paths", raw, obj, raw, raw)
objects = bind("client_exec_objects", obj, obj, nullable, nullable)
publish = bind("client_publish", raw, raw)

name = "_snakeeyes_execution"
key = name.encode()
assert name not in sys.modules
original_sourcefile = external._get_sourcefile
original_fixup = external._fix_up_module
log = []


def fixup(*args):
    log.append(args[1:])
    return original_fixup(*args)


def fail(*args):
    raise LookupError("failed importlib helper")


try:
    mod = publish(b"answer = 42", key)
    assert sys.modules[name] is mod and isinstance(mod, types.ModuleType)
    assert mod.answer == 42 and mod.__builtins__ is vars(builtins)
    code = compile("answer += 1", "original.py", "exec")
    assert execute(key, code) is mod and mod.answer == 43
    assert execute_ex(key, code, b"changed.py") is mod and mod.answer == 44
    assert mod.__file__ == "changed.py"

    external._fix_up_module = fixup
    source, cached = "manual.py", "manual.pyc"
    assert objects(name, code, id(source), id(cached)) is mod
    assert log[-1] == (name, source, cached)
    assert objects(name, code, None, None) is mod
    assert log[-1] == (name, "original.py")
    assert paths(key, code, b"file-\xff", b"cached.pyc") is mod
    assert log[-1] == (name, os.fsdecode(b"file-\xff"), "cached.pyc")

    external._get_sourcefile = lambda file: "inferred.py"
    assert paths(key, code, None, b"cache.pyc") is mod
    assert log[-1] == (name, "inferred.py", "cache.pyc")
    external._get_sourcefile = fail
    assert paths(key, code, None, b"cache.pyc") is mod
    assert log[-1] == (name, "original.py", "cache.pyc")
    external._get_sourcefile = original_sourcefile

    external._fix_up_module = fail
    try:
        execute(key, code)
    except LookupError:
        assert sys.modules[name] is mod
    else:
        raise AssertionError("fixup error was lost")
    external._fix_up_module = original_fixup

    try:
        publish(b"bad =", key)
    except SyntaxError:
        assert sys.modules[name] is mod
    else:
        raise AssertionError("invalid source accepted")

    try:
        publish(b"raise ZeroDivisionError", key)
    except ZeroDivisionError:
        assert name not in sys.modules
    else:
        raise AssertionError("evaluation failed without propagating an error")

    replaced = publish(b"import sys\nsys.modules[__name__] = 17", key)
    assert replaced == 17 and sys.modules[name] is replaced
    try:
        publish(b"import sys\ndel sys.modules[__name__]", key)
    except ImportError:
        assert name not in sys.modules
    else:
        raise AssertionError("missing cache entry accepted")

    try:
        execute(b"\xff", code)
    except UnicodeDecodeError:
        pass
    else:
        raise AssertionError("invalid module name accepted")
finally:
    external._get_sourcefile = original_sourcefile
    external._fix_up_module = original_fixup
    sys.modules.pop(name, None)


# The exact dictionary path propagates a KeyError from the key's hash.
# Removal runs after the exception from evaluation has been saved.
class FailingRemoval(str):
    fail = False

    def __hash__(self):
        if self.fail:
            self.fail = False
            raise KeyError("during removal")
        return super().__hash__()


class Reinstate:
    def __del__(self):
        assert name not in sys.modules
        events.append("removed")
        sys.modules[name] = installed


events = []
installed = object()
original = ZeroDivisionError("during evaluation")
tracked = FailingRemoval(name)
try:
    mod = types.ModuleType(name)
    mod.tracked = tracked
    mod.original = original
    sys.modules[name] = mod
    fail_remove = compile("tracked.fail = True\nraise original", "failed.py", "exec")
    try:
        objects(tracked, fail_remove, None, None)
    except KeyError as collision:
        assert collision.args == ("during removal",)
        assert collision.__context__ is original
        assert not tracked.fail and sys.modules[name] is mod
    else:
        raise AssertionError("error from removal was lost")

    mod.Reinstate = Reinstate
    mod.sys = sys
    replace_raise = compile(
        "sys.modules[__name__] = Reinstate()\nraise original", "replace.py", "exec"
    )
    try:
        execute(key, replace_raise)
    except ZeroDivisionError as error:
        assert error is original
        assert events == ["removed"] and sys.modules[name] is installed
    else:
        raise AssertionError("evaluation error was lost after successful removal")
finally:
    sys.modules.pop(name, None)
    original.__traceback__ = None
