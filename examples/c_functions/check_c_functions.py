import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
obj, ptr = c.py_object, c.c_void_p


def fn(name, result, *args):
    f = getattr(lib, name)
    f.argtypes, f.restype = args, result
    return f


entry = fn("inspect_method", ptr, c.c_uint)
echo = fn("inspect_echo", ptr)()
flags = fn("client_flags", c.c_int, obj)
code = fn("client_code", ptr, obj)
self_of = fn("client_self", ptr, obj)
new = fn("client_new", obj, ptr, ptr)
extended = fn("client_extended", obj, ptr, ptr, ptr)
macro = fn("client_macro", obj, ptr, ptr)
macro_ex = fn("client_macro_ex", obj, ptr, ptr, ptr)
method = fn("client_method", obj, ptr, ptr, ptr, ptr)
direct = fn("client_direct", obj, obj, obj)


class Owner:
    pass


value, owner, module = object(), Owner(), Owner()
for make in [new, macro]:
    f = make(entry(0), id(owner))
    assert f.__name__ == "echo" and f.__doc__ == "Return the input."
    assert flags(f) == 8 and code(f) == echo and self_of(f) == id(owner)
    assert direct(f, value) is f(value) is value
    assert make(entry(1), id(owner))() is owner
    assert self_of(make(entry(1), None)) is None
    assert direct(make(entry(0), None), value) is value

for make in [extended, macro_ex]:
    f = make(entry(0), id(owner), id(module))
    assert f.__module__ is module and f.__self__ is owner
    assert direct(f, None) is None
    assert make(entry(5), None, None)(1, 2) == (1, 2)
    assert make(entry(6), None, None)(1, a=2) == ((1,), {"a": 2})
    assert make(entry(7), None, None)(5, 4, 3) == 3
    assert make(entry(8), None, None)(x=1, y=2) == ("x", "y")
del f

f = method(entry(3), id(owner), id(module), id(Owner))
assert f(value, key=owner) is Owner
assert self_of(f) == id(owner) and flags(f) == 642
del f
g = new(entry(2), id(owner))
assert self_of(g) is None and flags(g) == 36 and g() is None
ref = weakref.ref(owner)
del owner
gc.collect()
assert ref() is not None
del g
gc.collect()
assert ref() is None

for invalid in (
    lambda: new(entry(4), None),
    lambda: extended(entry(3), None, None),
    lambda: method(entry(0), None, None, id(Owner)),
    lambda: code(value), lambda: flags(value), lambda: self_of(value),
):
    try:
        invalid()
    except SystemError:
        pass
    else:
        raise AssertionError("expected invalid method or argument")


# The outer call holds the callable and its arguments across reentry.
# The inner Python callback can mutate the world on either exit.
relay = new(entry(9), None)
echo_fn = new(entry(0), None)
events = []
original = LookupError("relay")


def success():
    events.append("called")
    return echo_fn(value)


def failure():
    events.append("raised")
    raise original


def through_native(callback):
    return relay(callback)


before = sys.getrefcount(value)
result = through_native(success)
assert result is value and sys.getrefcount(value) == before + 1
del result
assert sys.getrefcount(value) == before
assert through_native(lambda: None) is None
assert through_native(lambda: relay) is relay
assert through_native(lambda: through_native(success)) is value
try:
    through_native(failure)
except LookupError as caught:
    assert caught is original
else:
    raise AssertionError("callback exception was lost")
assert events == ["called", "called", "raised"]
assert sys.getrefcount(value) == before


# Mirror the alternating stack in NestedSafety.v. Each nullary frame
# captures a particular callable and a particular argument.
def thunk(fn, argument):
    def run():
        return fn(argument)

    return run


for depth in (0, 2, 20):
    returning = thunk(echo_fn, value)
    raising = thunk(relay, None)
    for _ in range(depth):
        returning = thunk(relay, returning)
        raising = thunk(relay, raising)
    saved = sys.getrefcount(value)
    result = relay(returning)
    assert result is value and sys.getrefcount(value) == saved + 1
    del result
    assert sys.getrefcount(value) == saved
    try:
        relay(raising)
    except TypeError as exc:
        tb = exc.__traceback__.tb_next
        for _ in range(depth + 1):
            assert tb.tb_frame.f_code is raising.__code__
            tb = tb.tb_next
        assert tb is None
    else:
        raise AssertionError("a non-callable reached through relays must raise")
    del returning, raising
assert sys.getrefcount(value) == before


# The old descriptor is acquired before the primary getter runs. A
# class mutation during that getter must survive either kind of exit.
def check_reentrant_lookup(missing, keep_owner):
    trace = []
    error = AttributeError("field") if missing else RuntimeError("field")

    class Old:
        def __get__(self, receiver, owner):
            assert receiver is target and owner is Subject
            trace.append("bind")

            def saved(name):
                assert name is literal
                trace.append("saved")
                return name

            return saved

    def replacement(self, name):
        assert self is target and name is literal
        trace.append("replacement")
        return self

    class Subject:
        __getattr__ = Old()

        def __getattribute__(self, name):
            assert self is target and name is literal
            trace.append("primary")
            Subject.__getattr__ = replacement
            raise error

    target = Subject()
    old = weakref.ref(vars(Subject)["__getattr__"])
    owner = old() if keep_owner else None

    def read():
        return target.field

    literal, = read.__code__.co_names
    try:
        answer = through_native(read)
    except RuntimeError as exc:
        assert not missing and exc is error and trace == ["primary"]
    else:
        assert missing and answer is literal and trace == ["primary", "bind", "saved"]
    assert vars(Subject)["__getattr__"] is replacement
    assert old() is owner
    del owner
    gc.collect()
    assert old() is None
    if missing:
        assert through_native(read) is target
        assert trace[-2:] == ["primary", "replacement"]


for is_miss in (True, False):
    for retained in (True, False):
        check_reentrant_lookup(is_miss, retained)


# Match Palladium's ManagerWitness. These callable instances have no
# descriptor binding step. The property replaces the class entry only
# after WITH has acquired the old exit. The next use sees the edit.
def check_saved_exit(case):
    events = []
    normal = case in {"normal", "reject"}
    entry_error, outer, truth_error = LookupError(), RuntimeError(), ValueError()

    class BodyError(Exception):
        def __bool__(self):
            assert self is error and sys.exception() is self
            events.append("test")
            if case == "truth":
                raise truth_error
            return case == "suppress"

    error = BodyError()

    class Enter:
        def __call__(self):
            return manager.field

    class Leave:
        def __call__(self, cls, value, tb):
            assert self is saved()
            events.append("exit")
            if normal:
                assert cls is value is tb is None and sys.exception() is outer
                if case == "reject":
                    raise error
            else:
                assert cls is BodyError and value is sys.exception() is error
                assert tb is error.__traceback__
                if case == "replace":
                    raise outer
            return echo_fn(value)

    class Manager:
        __enter__ = Enter()
        __exit__ = Leave()

        @property
        def field(self):
            events.append("get")
            Manager.__exit__ = replacement
            if case == "entry":
                raise entry_error
            return self

    manager, replacement = Manager(), object()
    saved = weakref.ref(Manager.__exit__)

    def run():
        with manager as value:
            assert value is manager and Manager.__exit__ is replacement
            if events == ["get"]:
                gc.collect()
                assert saved() is not None
            events.append("body")
            if normal:
                return echo_fn(value)
            raise error
        return None

    try:
        raise error
    except BodyError:
        try:
            raise outer
        except RuntimeError:
            try:
                result = run()
            except (LookupError, BodyError, RuntimeError, ValueError) as exc:
                assert exc is {"entry": entry_error, "reject": error, "propagate": error,
                               "replace": outer, "truth": truth_error}[case]
            else:
                assert result is {"normal": manager, "suppress": None}[case]
            assert sys.exception() is outer and Manager.__exit__ is replacement
            expected = ["get"] if case == "entry" else ["get", "body", "exit"]
            if case in {"suppress", "propagate", "truth"}:
                expected.append("test")
            assert events == expected
            if case != "entry":
                try:
                    run()
                except TypeError:
                    assert events == expected + ["get", "body"]
                else:
                    raise AssertionError("second use must call the non-callable replacement")
        assert sys.exception() is error


for exit_case in ("normal", "reject", "suppress", "propagate", "replace", "truth", "entry"):
    check_saved_exit(exit_case)


# The same getter runs on different sides of the saved-exit lookup.
# Echo returns a new reference even when its result is then abandoned.
def check_manager_header(early, abort):
    events = []

    class Enter:
        def __call__(self):
            events.append("enter")
            return manager.field

    class Leave:
        def __call__(self, cls, value, tb):
            assert self is saved() and cls is value is tb is None
            events.append("exit")
            return echo_fn(None)

    class Manager:
        __enter__ = Enter()
        __exit__ = Leave()

        @property
        def field(self):
            events.append("get")
            Manager.__exit__ = replacement
            if abort:
                raise LookupError
            return self

    def direct(x, body):
        with x as x:
            return body(x)

    def field(x, body):
        with x.field as x:
            return body(x)

    manager, replacement = Manager(), object()
    receiver, saved = weakref.ref(manager), weakref.ref(Manager.__exit__)
    try:
        result = (field if early else direct)(manager, echo_fn)
    except LookupError:
        assert abort and events == (["get"] if early else ["enter", "get"])
    except TypeError:
        assert early and not abort and events == ["get", "enter", "get"]
    else:
        assert not early and not abort
        assert result is manager and events == ["enter", "get", "exit"]
        del result
    assert Manager.__exit__ is replacement
    del manager
    gc.collect()
    assert receiver() is saved() is None


for before_entry in (True, False):
    for abort_getter in (True, False):
        check_manager_header(before_entry, abort_getter)


# Both "as x" assignments target the same function local. An inner
# exit failure keeps the newer assignment. An entry failure skips it.
def check_nested_binding(fail_at):
    events, calls = [], []
    old_handler = RuntimeError()
    second = "field"

    class Enter:
        def __call__(self):
            return manager.field

    class Leave:
        def __call__(self, cls, value, tb):
            assert value is sys.exception() and tb is value.__traceback__
            assert cls is (LookupError if fail_at == 2 else TypeError)
            events.append("suppress")
            return echo_fn(value)

    class Manager:
        __enter__ = Enter()
        __exit__ = Leave()

        @property
        def field(self):
            Manager.__exit__ = replacement
            events.append("get")
            if fail_at == len(events):
                raise LookupError
            return self if len(events) == 1 else second

    def nested(manager, x, echo):
        with manager as x:
            with manager as x:
                return echo(x)
            return x
        return echo(x)

    def record(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            if frame.f_code is nested.__code__:
                calls.append(frame.f_locals["x"])
            else:
                assert frame.f_code is Leave.__call__.__code__
                calls.append("exception")

    manager, replacement = Manager(), object()
    previous = sys.getprofile()
    try:
        raise old_handler
    except RuntimeError:
        try:
            sys.setprofile(record)
            result = nested(manager, None, echo_fn)
        except LookupError:
            assert fail_at == 1 and not calls and events == ["get"]
        else:
            assert events == ["get", "get", "suppress"]
            assert fail_at != 1
            if fail_at == 2:
                assert result is manager and calls == ["exception", manager]
            else:
                assert result is second and calls == [second, "exception", second]
        finally:
            sys.setprofile(previous)
        assert sys.exception() is old_handler
        assert Manager.__exit__ is replacement


for failing_entry in (None, 1, 2):
    check_nested_binding(failing_entry)


# These clients protect the same manager operation. A normal
# cleanup preserves its exit, an explicit return overrides it, and
# recovery or re-raising can nest inside a cleanup or a handler.
def rescue(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    except:
        return retry(x)


def discard_answer(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    finally:
        retry(x)


def return_instead(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    finally:
        return retry(echo)


def recover_again(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    finally:
        try:
            return retry(x)
        except:
            return echo(x)


def propagate_retry(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    except:
        try:
            return retry(x)
        finally:
            raise


def check_cleanup(client, installed, abort, reject):
    seen = []
    previous, caught, lookup = RuntimeError(), TypeError(), LookupError()
    field = "field"

    class Enter:
        def __call__(self):
            return manager.field

    class Saved:
        def __call__(self, cls, value, tb):
            assert cls is value is tb is None
            return echo_fn(value)

    class Replacement:
        def __call__(self, *args):
            if len(args) == 3:
                assert args == (None, None, None)
                assert sys.exception() is previous
                raise caught
            (x,) = args
            active = sys.exception()
            seen.append((x, active))
            raise previous if active is caught else caught

    replacement = Replacement()

    class Manager:
        __enter__ = Enter()
        __exit__ = Saved() if installed else replacement

        @property
        def field(self):
            Manager.__exit__ = replacement
            if abort:
                raise lookup if installed else caught
            return self if installed else field

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            if frame.f_code is client.__code__:
                # A C profile event exposes caller locals and the active
                # exception. Check the returned identity separately.
                seen.append((frame.f_locals["x"], sys.exception()))
            else:
                assert frame.f_code is Saved.__call__.__code__
                seen.append((None, sys.exception()))

    profile = sys.getprofile()
    manager = Manager()
    try:
        raise previous
    except RuntimeError:
        try:
            sys.setprofile(observe)
            outcome = client(manager, caught, echo_fn, replacement if reject else echo_fn)
        except (TypeError, RuntimeError, LookupError) as exc:
            raised, outcome = True, exc
        else:
            raised = False
        finally:
            sys.setprofile(profile)
        assert sys.exception() is previous
        assert Manager.__exit__ is replacement

    x = caught if abort else manager if installed else field
    pending = lookup if abort and installed else None if installed else caught
    expected = [] if abort else [(x, previous)]
    if installed and not abort:
        expected.append((None, previous))
    if client not in (rescue, propagate_retry) or pending is not None:
        argument = echo_fn if client is return_instead else x
        expected.append((argument if reject else x, pending if pending is not None else previous))
        if reject:
            pending = previous if pending is caught else caught
            if client is recover_again:
                expected.append((x, pending))
                pending = None
        elif client not in (discard_answer, propagate_retry):
            pending = None
            x = argument
    assert seen == expected
    assert raised == (pending is not None)
    assert outcome is (pending if raised else x)


for routine in (rescue, discard_answer, return_instead, recover_again, propagate_retry):
    for saved in (False, True):
        for abort_getter in (False, True):
            for reject_call in (False, True):
                check_cleanup(routine, saved, abort_getter, reject_call)


def no_active_handler(x, echo):
    try:
        raise
    except:
        try:
            return echo(x)
        finally:
            raise


def inherited_handler(x, echo):
    try:
        return echo(x)
    finally:
        raise


def check_active(client, x):
    seen = []

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            assert frame.f_code is client.__code__
            seen.append((frame.f_locals["x"], sys.exception()))

    profile = sys.getprofile()
    enclosing = sys.exception()
    try:
        sys.setprofile(observe)
        client(x, echo_fn)
    except RuntimeError as error:
        assert seen == [(x, error)]
        if client is inherited_handler:
            assert error is enclosing is x
        else:
            assert enclosing is None
    else:
        raise AssertionError("bare raise returned normally")
    finally:
        sys.setprofile(profile)
    assert sys.exception() is enclosing


check_active(no_active_handler, "field")
try:
    raise RuntimeError()
except RuntimeError as outer:
    check_active(inherited_handler, outer)


# The complete target must be valid before any member can match.
# A class check in an except clause uses the exception hierarchy.
class NoMatchHooks(type):
    def __instancecheck__(cls, obj):
        raise AssertionError("unexpected instance hook")

    def __subclasscheck__(cls, sub):
        # Normalizing "raise original" can ask this question
        # before Python enters the except machinery.
        if cls is BodyError and sub is cls and sys.exception() is None:
            return True
        raise AssertionError("unexpected subclass hook during matching")


class FamilyError(Exception, metaclass=NoMatchHooks):
    pass


class BodyError(FamilyError):
    pass


class MissError(FamilyError):
    pass


def select_handler(fail, probe, first, second, echo, x):
    try:
        return fail(x)
    except probe(first):
        return echo(x)
    except echo(second):
        return echo(second)


def check_handler(case, first, second, count):
    original = BodyError()
    replacement = RuntimeError()
    seen = []

    def failure(arg):
        if sys.exception() is None:
            assert arg is original
            raise original
        assert arg is first and sys.exception() is original
        raise replacement

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            assert frame.f_code is select_handler.__code__
            seen.append(sys.exception())

    fail = echo_fn if case == "success" else failure
    probe = failure if case == "guard_error" else echo_fn
    profile = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = select_handler(fail, probe, first, second, echo_fn, original)
    except BodyError as error:
        assert case == "miss"
        assert error is original and error.__context__ is None
    except TypeError as error:
        assert case in ("invalid", "nested")
        assert error.__context__ is original
    except RuntimeError as error:
        assert case == "guard_error"
        assert error is replacement and error.__context__ is original
    else:
        assert case in ("success", "exact", "tuple", "later")
        assert result is (second if case == "later" else original)
    finally:
        sys.setprofile(profile)
    assert sys.exception() is None
    assert seen == [None if case == "success" else original] * count


check_handler("success", (BodyError, "field"), FamilyError, 1)
check_handler("exact", BodyError, FamilyError, 2)
check_handler("tuple", (MissError, FamilyError), FamilyError, 2)
check_handler("later", MissError, FamilyError, 3)
check_handler("miss", (), MissError, 2)
check_handler("invalid", (BodyError, "field"), FamilyError, 1)
check_handler("nested", ((MissError, FamilyError),), FamilyError, 1)
check_handler("guard_error", BodyError, FamilyError, 0)
