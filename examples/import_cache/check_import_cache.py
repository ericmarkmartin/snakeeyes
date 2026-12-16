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
    check_aliases(status)


def check_aliases(status):
    events = []

    class Key(str):
        @property
        def __spec__(self):
            events.append("spec")
            return self

        @property
        def _initializing(self):
            events.append("flag")
            return self

        def __bool__(self):
            events.append("truth")
            return True

    key = Key(name)

    def wait(k):
        events.append(("wait", k is key))
        return k

    previous = bootstrap._lock_unlock_module
    try:
        # The two mapping captures alias both lookup results.
        sys.modules[name] = sys.modules
        before = sys.getrefcount(sys.modules)
        status(name, 1)
        assert before == sys.getrefcount(sys.modules)
        del sys.modules[name]

        # The key itself fills all five result roles. Leave only the
        # original key/value storage and the caller's own reference.
        sys.modules[key] = key
        bootstrap._lock_unlock_module = wait
        before = sys.getrefcount(key)
        status(key, 1)
        assert before == sys.getrefcount(key)
        assert events == ["spec", "flag", "truth", ("wait", True)]
        assert sys.modules[key] is key
    finally:
        bootstrap._lock_unlock_module = previous
        sys.modules.pop(name, None)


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


def check_reentrant_add():
    # Replacing a nonmodule can run a finalizer inside the mapping
    # write. The write succeeds even if that finalizer undoes it.
    observed = []
    owners = []

    class Evict:
        def __del__(self):
            module = sys.modules.pop(name)
            observed.append(weakref.ref(module))
            if keep:
                owners.append(module)

    class Bypass:
        @property
        def __spec__(self):
            sys.modules[name] = Evict()
            return None

    try:
        for keep in (False, True):
            for entry, arg in ((add, name), (add_bytes, raw), (add_ref, raw), (get_or_add, name)):
                observed.clear()
                sys.modules[name] = Bypass() if entry is get_or_add else Evict()
                if keep or entry is add_ref:
                    module = entry(arg)
                    assert len(observed) == 1 and observed[0]() is module
                    assert isinstance(module, types.ModuleType) and module.__name__ == name
                    if keep:
                        assert owners == [module]
                    owners.clear()
                    assert observed[0]() is module
                    del module
                else:
                    try:
                        entry(arg)
                    except RuntimeError as error:
                        assert "does not hold a strong reference" in str(error)
                    else:
                        raise AssertionError("borrow from an unretained module succeeded")
                assert name not in sys.modules
                assert len(observed) == 1 and observed[0]() is None
    finally:
        owners.clear()
        sys.modules.pop(name, None)


check_reentrant_add()


def check_rejected_write():
    # CPython compares this key once during lookup and again when
    # assigning the replacement. Fail exactly the second comparison.
    class Key:
        def __hash__(self):
            return hash(name)

        def __eq__(self, other):
            comparisons.append(other == name)
            if len(comparisons) == 2:
                raise failure
            return True

    key = Key()
    comparisons = []
    foreign = object()
    failure = LookupError("cache assignment")
    assert name not in sys.modules
    sys.modules[key] = foreign
    try:
        baseline = sys.getrefcount(foreign)
        for entry in (add_bytes, add_ref):
            comparisons.clear()
            try:
                entry(raw)
            except LookupError as error:
                assert error is failure
            else:
                raise AssertionError("assignment failure was hidden")
            assert comparisons == [True, True]
            assert sys.modules[key] is foreign
            assert sys.getrefcount(foreign) == baseline
    finally:
        sys.modules.pop(key, None)


check_rejected_write()


def check_name_handler():
    import codecs

    saved = codecs.lookup_error("strict")
    events = []

    def replace(error):
        events.append((error.object, error.start, error.end))
        return name, error.end

    assert name not in sys.modules
    try:
        codecs.register_error("strict", replace)
        for entry in (add_bytes, add_ref):
            module = entry(b"\xff")
            assert module is sys.modules.pop(name)
            assert module.__name__ == name
            assert events == [(b"\xff", 0, 1)]
            events.clear()
            del module
    finally:
        codecs.register_error("strict", saved)
        sys.modules.pop(name, None)


check_name_handler()


def check_insertion_aliases():
    # The displaced value may itself be the mapping or the decoded
    # name. CPython reuses its one-character Latin-1 name here.
    key = "ø"
    assert key not in sys.modules
    try:
        for value in (sys.modules, key):
            for entry in (add_ref, add_bytes):
                count = sys.getrefcount(value)
                sys.modules[key] = value
                module = entry(key.encode())
                assert module is sys.modules.pop(key)
                assert module.__name__ is key
                del module
                assert sys.getrefcount(value) == count
    finally:
        sys.modules.pop(key, None)


def check_post_write_replacement():
    other = types.ModuleType(name)
    seen = []

    class ReplaceOnDrop:
        def __del__(self):
            seen.append(weakref.ref(sys.modules[name]))
            sys.modules[name] = other

    try:
        sys.modules[name] = ReplaceOnDrop()
        module = add_ref(raw)
        assert sys.modules[name] is other and seen[0]() is module
        assert module is not other and module.__name__ == name
        del module
        assert seen[0]() is None and add_ref(raw) is other
    finally:
        sys.modules.pop(name, None)


check_insertion_aliases()
check_post_write_replacement()


def check_add_then_get():
    import traceback

    current = bind("inspect_add_then_get", c.c_char_p, c.py_object, c.py_object)
    events = []
    watched = []

    def retire(_):
        events.append("retire")
        if mode == "at_release":
            events.append(sys.modules.get(name) is replacement)
            sys.modules[name] = None

    class BetweenLocals:
        def __del__(self):
            events.append(("between", watched[0]() is not None))

    class Key(str):
        def __hash__(self):
            events.append("read")
            if not watched:
                old = sys.modules.pop(name)
                assert old.__spec__ is None
                watched.append(weakref.ref(old, retire))
                if mode == "error":
                    # The traceback will retain this frame. Leave only the C owner.
                    del old
                    raise failure
                if mode in ("traceback", "duplicate"):
                    # CPython 3.13 frame_tp_clear clears the fast locals in order.
                    # Place a finalizer between two occurrences of the same module.
                    between = BetweenLocals()
                    if mode == "duplicate":
                        alias = old
                    raise failure
                if mode == "same" or mode.startswith("second_"):
                    sys.modules[name] = old
                if mode in ("other", "at_release"):
                    sys.modules[name] = replacement
                if mode == "key":
                    sys.modules[name] = self
                if mode == "none":
                    sys.modules[name] = None
            else:
                events.append(watched[0]() is not None)
                if mode.startswith("second_"):
                    sys.modules.pop(name)
                    if mode == "second_replace":
                        sys.modules[name] = replacement
                    if mode == "second_raise":
                        raise failure
            return hash(name)

    key = Key(name)
    replacement = types.ModuleType(name)
    failure = KeyError("checking current entry")
    try:
        for mode in (
            "same", "other", "none", "miss", "error", "traceback", "duplicate", "invalid",
            "key", "second_replace", "second_miss", "second_raise", "at_release",
        ):
            events.clear()
            watched.clear()
            key_roots = sys.getrefcount(key)
            try:
                result = current(b"\xff" if mode == "invalid" else raw, key, absent)
            except UnicodeDecodeError:
                assert mode == "invalid" and not events and not watched
            except KeyError as error:
                assert mode in ("error", "traceback", "duplicate", "second_raise") and error is failure
                if mode in ("traceback", "duplicate"):
                    assert events == ["read"] and watched[0]() is not None
                    traceback.clear_frames(error.__traceback__)
                    if mode == "duplicate":
                        assert events == ["read", ("between", True), "retire"]
                    else:
                        assert events == ["read", "retire", ("between", False)]
                elif mode == "second_raise":
                    assert events == ["read", "read", True, "retire"]
                else:
                    assert events == ["read", "retire"]
                error.__traceback__ = None
            else:
                if mode == "same":
                    assert events == ["read", "read", True]
                    assert sys.modules.pop(name) is result and watched[0]() is result
                    del result
                    assert events[-1] == "retire"
                elif mode == "other":
                    assert events == ["read", "read", True, "retire"]
                    assert sys.modules.pop(name) is result is replacement
                elif mode == "key":
                    assert events == ["read", "read", True, "retire"]
                    assert sys.modules.pop(name) is result is key
                    assert sys.getrefcount(key) == key_roots + 1
                    del result
                    assert sys.getrefcount(key) == key_roots
                elif mode == "at_release":
                    assert events == ["read", "read", True, "retire", True]
                    assert result is replacement and sys.modules.pop(name) is None
                elif mode in ("second_replace", "second_miss"):
                    assert events == ["read", "read", True, "retire"]
                    assert result is absent
                    if mode == "second_replace":
                        assert sys.modules.pop(name) is replacement
                elif mode == "none":
                    assert events == ["read", "retire"]
                    assert sys.modules.pop(name) is result is None
                else:
                    assert mode == "miss" and result is absent
                    assert events == ["read", "retire"]
            assert name not in sys.modules
            assert not watched or watched[0]() is None
    finally:
        sys.modules.pop(name, None)


check_add_then_get()
