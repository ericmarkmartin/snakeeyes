"""Module-cache observations, re-entrant replacement and borrowed additions."""

import ctypes as c
import importlib._bootstrap as bootstrap
import sys
import types
import weakref

lib = c.PyDLL(sys.argv[1])


def bind(name, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = c.py_object
    return f


table = bind("inspect_table")
get = bind("inspect_get", c.py_object, c.py_object)
add = bind("inspect_add", c.py_object)
add_bytes = bind("inspect_add_bytes", c.c_char_p)
add_ref = bind("client_add_ref", c.c_char_p)
get_or_add = bind("client_get_or_add", c.py_object)
absent = object()

parent = "_snakeeyes_cache"
name = parent + ".mód"
raw = name.encode()
assert table() is sys.modules
assert name not in sys.modules and parent not in sys.modules
assert get(name, absent) is absent
assert name not in sys.modules
for insert in (add_bytes, add_ref):
    try:
        insert(b"\xff")
    except UnicodeDecodeError:
        pass
    else:
        raise AssertionError("invalid UTF-8 accepted")

failure = RuntimeError("spec lookup failed")


class Broken:
    @property
    def __spec__(self):
        raise failure


class Replace:
    @property
    def __spec__(self):
        sys.modules[name] = replacement
        return None


class Remove:
    def __bool__(self):
        del sys.modules[name]
        return False


class BadKey(str):
    def __hash__(self):
        raise KeyError(self)


previous = bootstrap._lock_unlock_module
try:
    created = get_or_add(name)
    assert isinstance(created, types.ModuleType)
    assert created.__name__ == name and parent not in sys.modules
    assert created is get(name, absent) is get_or_add(name) is sys.modules[name]
    assert add(name) is add_ref(raw) is add_bytes(raw) is created

    sys.modules[name] = None
    assert get(name, absent) is None and get_or_add(name) is None
    assert isinstance(add_ref(raw), types.ModuleType)

    foreign = object()
    sys.modules[name] = foreign
    assert get(name, absent) is foreign and get_or_add(name) is foreign
    replacement = add(name)
    assert replacement is sys.modules[name] and isinstance(replacement, types.ModuleType)

    sys.modules[name] = Replace()
    assert get(name, absent) is absent
    assert sys.modules[name] is replacement

    replacement.__spec__ = types.SimpleNamespace(_initializing=Remove())
    assert get(name, absent) is absent and name not in sys.modules

    sys.modules[name] = replacement
    replacement.__spec__ = types.SimpleNamespace(_initializing=True)
    waits = []
    bootstrap._lock_unlock_module = waits.append
    assert get(name, absent) is replacement
    assert waits == [name]
    bootstrap._lock_unlock_module = previous

    broken = Broken()
    sys.modules[name] = broken
    try:
        get_or_add(name)
    except RuntimeError as exc:
        assert exc is failure
    else:
        raise AssertionError("initialization error treated as a miss")
    assert sys.modules[name] is broken

    try:
        get(BadKey(name), absent)
    except KeyError:
        pass
    else:
        raise AssertionError("dictionary key failure treated as a miss")
finally:
    bootstrap._lock_unlock_module = previous
    sys.modules.pop(name, None)


def check_module_status():
    inspect = lib.inspect_module_status
    inspect.argtypes = (c.py_object, c.POINTER(c.c_int))
    inspect.restype = c.c_int

    def status(key, expected, error=None):
        recorded = c.c_int(-99)
        if error is None:
            assert inspect(key, recorded) == expected
        else:
            try:
                inspect(key, recorded)
            except Exception as raised:
                assert raised is error
            else:
                raise AssertionError("lookup exception lost")
        assert recorded.value == expected

    events = []
    final = object()

    class New:
        def __del__(self):
            events.append("drop-replacement")

    class Swap:
        @property
        def __spec__(self):
            events.append("replace")
            sys.modules[name] = New()
            return None

        def __del__(self):
            # At this point the cache holds the only reference to the
            # replacement, apart from the getrefcount argument.
            events.append(("drop-original", sys.getrefcount(sys.modules[name])))
            sys.modules[name] = final

    second_error = KeyError("second lookup")

    class SecondFailure(str):
        reads = 0

        def __hash__(self):
            self.reads += 1
            events.append(("hash", self.reads))
            if self.reads == 2:
                del sys.modules[name]
                raise second_error
            return super().__hash__()

    class Mark:
        def __del__(self):
            events.append("drop-mark")

    try:
        status(name, 0)
        sys.modules[name] = None
        status(name, 1)
        saved = Mark()
        sys.modules[name] = saved
        before = sys.getrefcount(saved)
        status(name, 1)
        assert sys.getrefcount(saved) == before
        del sys.modules[name], saved
        assert events == ["drop-mark"]

        # An initializing lookup changes the entry and release of the
        # original object changes it again. The status stays a miss.
        events.clear()
        sys.modules[name] = Swap()
        status(name, 0)
        assert events == ["replace", ("drop-original", 2), "drop-replacement"]
        assert sys.modules[name] is final

        # A failure in the second read must survive release of the
        # first object, even when the hash callback removed it.
        events.clear()
        sys.modules[name] = Mark()
        status(SecondFailure(name), -1, second_error)
        assert events == [("hash", 1), ("hash", 2), "drop-mark"]
        assert name not in sys.modules

        sys.modules[name] = Broken()
        status(name, -1, failure)
        sys.modules[name] = types.SimpleNamespace(
            __spec__=types.SimpleNamespace(_initializing=Remove())
        )
        status(name, 0)
        assert name not in sys.modules
    finally:
        sys.modules.pop(name, None)

    check_init_callbacks(status, inspect)


def check_init_callbacks(status, inspect):
    # In a successful initialization each of the three nested references
    # has an observable finalizer. Only the last one determines the miss.
    events = []
    transient = object()
    fresh = object()
    failure = RuntimeError("lock helper")

    class Flag:
        def __bool__(self):
            events.append("test")
            # Wrong return type raises in the caller, leaving no Python
            # traceback frame holding a reference to this instance.
            return 1 if mode == "bad flag" else True

        def __del__(self):
            events.append("drop flag")
            sys.modules[name] = transient

    class Spec:
        @property
        def _initializing(self):
            events.append("flag")
            return Flag()

        def __del__(self):
            events.append(("drop spec", sys.modules[name] is transient))
            if mode != "bad flag":
                sys.modules[name] = current()

    class Source:
        @property
        def __spec__(self):
            events.append("spec")
            return Spec()

        def __del__(self):
            events.append("drop old")

    class Waited:
        def __del__(self):
            events.append("drop waiter")
            sys.modules[name] = fresh

    def wait(key):
        events.append(("wait", key, sys.modules[key] is current()))
        if mode == "bad wait":
            del sys.modules[key]
            raise failure
        return Waited()

    previous = bootstrap._lock_unlock_module
    prefix = ["spec", "flag", "test", "drop flag", ("drop spec", True)]
    try:
        bootstrap._lock_unlock_module = wait
        for mode in ("replace", "bad wait", "bad flag"):
            events.clear()
            sys.modules[name] = Source()
            current = weakref.ref(sys.modules[name])
            if mode == "replace":
                status(name, 0)
                assert sys.modules[name] is fresh
                assert events == prefix + [("wait", name, True), "drop waiter", "drop old"]
            elif mode == "bad wait":
                status(name, -1, failure)
                assert name not in sys.modules
                assert events == prefix + [("wait", name, True), "drop old"]
            else:
                recorded = c.c_int(-99)
                try:
                    inspect(name, recorded)
                except TypeError as error:
                    assert "__bool__" in str(error)
                else:
                    raise AssertionError("invalid truth result accepted")
                assert recorded.value == -1 and sys.modules[name] is transient
                assert events == prefix + ["drop old"]
            assert current() is None
    finally:
        bootstrap._lock_unlock_module = previous
        sys.modules.pop(name, None)


check_module_status()
