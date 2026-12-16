"""Execute and replace modules while checking cache and path effects."""

import builtins
import ctypes as c
import gc
import importlib._bootstrap as bootstrap
import importlib._bootstrap_external as external
import os
import sys
import types
import weakref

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


# A code object compiled in expression mode can return a temporary.
# Its last release precedes the lookup that supplies the API result.
class LateResult:
    def __del__(self):
        events.append(sys.modules[name])
        sys.modules[name] = installed


try:
    events.clear()
    mod = types.ModuleType(name)
    mod.LateResult = LateResult
    sys.modules[name] = mod
    expr = compile("LateResult()", "late.py", "eval")
    assert execute(key, expr) is installed
    assert events == [mod] and sys.modules[name] is installed
finally:
    sys.modules.pop(name, None)


# A non-string collision in a real module dictionary can raise on the
# presence probe or during installation, before the code ever runs.
class BuiltinsKey:
    def __init__(self):
        self.fail_at = None
        self.calls = 0

    def __hash__(self):
        return hash("__builtins__")

    def __eq__(self, other):
        if isinstance(other, str) and other == "__builtins__":
            self.calls += 1
            if self.calls == self.fail_at:
                raise RuntimeError("builtins collision", self.calls)
        return self is other


try:
    assign = compile("reached = True", "builtins.py", "exec")
    for during_write in (False, True):
        mod = types.ModuleType(name)
        collision = BuiltinsKey()
        vars(mod)[collision] = None
        # An unsuccessful probe can visit a colliding entry repeatedly.
        # Count its visits on this same dictionary before arming the key.
        assert "__builtins__" not in vars(mod) and collision.calls > 0
        fail_at = 1 + (collision.calls if during_write else 0)
        collision.calls = 0
        collision.fail_at = fail_at
        sys.modules[name] = mod
        try:
            execute(key, assign)
        except RuntimeError as exc:
            assert exc.args == ("builtins collision", fail_at)
            assert collision.calls == fail_at and name not in sys.modules
            assert "reached" not in vars(mod)
        else:
            raise AssertionError("builtins failure was lost")
    mod = types.ModuleType(name)
    held = mod.__builtins__ = {}
    sys.modules[name] = mod
    assert execute(key, assign) is mod
    assert mod.reached and mod.__builtins__ is held
finally:
    sys.modules.pop(name, None)


# Failure while resolving the external module leaves the cache intact.
# A successful fixup can have a result with its own finalizer.
class FixupResult:
    def __init__(self, namespace):
        self.namespace = namespace

    def __del__(self):
        self.namespace["marker"] = "released"
        events.append("released")


def temporary_result(namespace, *paths):
    events.append(paths)
    return FixupResult(namespace)


try:
    mod = types.ModuleType(name)
    sys.modules[name] = mod
    previous = bootstrap._bootstrap_external
    try:
        del bootstrap._bootstrap_external
        objects(name, assign, None, None)
    except AttributeError as exc:
        assert "_bootstrap_external" in str(exc)
    else:
        raise AssertionError("external lookup failure was lost")
    finally:
        bootstrap._bootstrap_external = previous
    assert sys.modules[name] is mod and "reached" not in vars(mod)
    assert mod.__builtins__ is vars(builtins)

    events.clear()
    mod.events = events
    guarded = compile("events.append(('evaluated', marker))", "metadata.py", "exec")
    external._fix_up_module = temporary_result
    assert objects(name, guarded, None, None) is mod
    assert events == [(name, "metadata.py"), "released", ("evaluated", "released")]
finally:
    external._fix_up_module = original_fixup
    sys.modules.pop(name, None)


# The module name and both paths are the same held Python object.
# The new result reference survives removal from the modules table.
class AliasName(str):
    pass


try:
    shared = AliasName(name)
    witness = weakref.ref(shared)
    mod = types.ModuleType(shared)
    mod.sys = sys
    sys.modules[shared] = mod
    log.clear()
    external._fix_up_module = fixup
    alias = compile(
        "sys.modules.__setitem__(__name__, __name__) or __name__", "alias.py", "eval"
    )
    result = objects(shared, alias, id(shared), id(shared))
    assert len(log) == 1 and len(log[0]) == 3 and all(x is shared for x in log[0])
    assert sys.modules.pop(name) is result and result is shared
    log.clear()
    del mod, shared
    gc.collect()
    assert witness() is result
    del result
    gc.collect()
    assert witness() is None
finally:
    external._fix_up_module = original_fixup
    sys.modules.pop(name, None)


# Once execution replaces this module's only owner, the dictionary
# retained by the API keeps the local sentinel alive through lookup.
class RemoveOnRetirement:
    def __del__(self):
        events.append(sys.modules.pop(name, None))


try:
    events.clear()
    sys.modules[name] = types.ModuleType(name)
    vars(sys.modules[name]).update(
        sys=sys, replacement=installed, RemoveOnRetirement=RemoveOnRetirement
    )
    detaching = compile(
        "owner = RemoveOnRetirement()\nsys.modules[__name__] = replacement",
        "detached.py",
        "exec",
    )
    assert objects(name, detaching, None, None) is installed
    assert events == [installed] and name not in sys.modules
finally:
    sys.modules.pop(name, None)
