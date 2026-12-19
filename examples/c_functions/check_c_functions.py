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


# In PolicyCost.v, each live native callback needs one argument pair.
# Observe the actual method boundaries independently of the C model's
# private allocation records. The earlier Python callers stay suspended.
def python_echo(x):
    return x


def python_relay(g):
    return g()


def policy_caller(fn, x):
    return fn(x)


def check_policy(depth, fails, mode):
    def select_relay(i):
        if mode == "python" or (mode == "alternate" and i % 2 == 0):
            return python_relay
        return relay

    if fails:
        target = thunk(select_relay(8), None)
    else:
        target = thunk(python_echo if mode == "python" else echo_fn, value)
    for i in range(depth):
        target = thunk(select_relay(i), target)

    events = []

    def profile(frame, event, fn):
        if event.startswith("c_") and (fn is echo_fn or fn is relay):
            events.append((event, fn))

    baseline = sys.getrefcount(value)
    previous = sys.getprofile()
    sys.setprofile(profile)
    try:
        try:
            answer = policy_caller(select_relay(depth), target)
        except TypeError as failure:
            assert fails
            tb = failure.__traceback__
            while tb.tb_next is not None:
                tb = tb.tb_next
            leaf = target if mode == "native" else python_relay
            assert tb.tb_frame.f_code is leaf.__code__
            del tb
        else:
            assert not fails and answer is value
            assert sys.getrefcount(value) == baseline + 1
            del answer
    finally:
        sys.setprofile(previous)
    assert sys.getrefcount(value) == baseline

    if mode == "python":
        methods = []
    elif mode == "native":
        methods = [relay] * (depth + 1) + [relay if fails else echo_fn]
    else:
        methods = [relay] * ((depth + 1) // 2) + ([] if fails else [echo_fn])
    closing = "c_exception" if fails else "c_return"
    assert events == (
        [("c_call", fn) for fn in methods]
        + [(closing, fn) for fn in reversed(methods)]
    ), (depth, fails, mode, events)


for depth in (0, 1, 2, 20):
    for fails in (False, True):
        for mode in ("native", "python", "alternate"):
            check_policy(depth, fails, mode)


# The same callable and argument can choose a different Echo body
# after the getter mutates the namespace. Observe each actual C entry.
def routed(use, x):
    return use(use(x).trigger)


def check_routed(before, after, fails):
    namespace = {"target": python_echo}
    error = LookupError("trigger")
    events = []

    class Subject:
        @property
        def trigger(self):
            events.append("get")
            namespace["target"] = echo_fn
            if fails:
                raise error
            return self

    x = Subject()

    def use(arg):
        assert arg is x
        changed = namespace["target"] is echo_fn
        events.append(("use", changed))
        in_python = after if changed else before
        return (python_echo if in_python else echo_fn)(arg)

    def profile(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            assert frame.f_code is use.__code__
            events.append(("native", namespace["target"] is echo_fn))

    previous = sys.getprofile()
    baseline = sys.getrefcount(x)
    sys.setprofile(profile)
    try:
        try:
            answer = routed(use, x)
        except LookupError as caught:
            assert fails and caught is error
            # The traceback itself holds the frame containing x.
            error.__traceback__ = None
        else:
            assert not fails and answer is x
            assert sys.getrefcount(x) == baseline + 1
            del answer
    finally:
        sys.setprofile(previous)

    assert sys.getrefcount(x) == baseline
    assert namespace["target"] is echo_fn
    expected = [("use", False)]
    if not before:
        expected.append(("native", False))
    expected.append("get")
    if not fails:
        expected.append(("use", True))
        if not after:
            expected.append(("native", True))
    assert events == expected


for first_python in (False, True):
    for second_python in (False, True):
        for getter_fails in (False, True):
            check_routed(first_python, second_python, getter_fails)


# Retaining the first argument matters before the outer call starts.
# The getter unlinks itself and changes the implementation of the
# already evaluated picker. The other field read sees the instance.
def sample(pick, obj, use):
    return pick(obj.field, use(obj.field))


def check_operand_lifetime(initial, reject):
    seen = []
    replacement = object()
    shadow = object()

    def pick(left, right):
        return right

    def first(left, right):
        return left

    class Old:
        def __get__(self, receiver, owner):
            assert receiver is obj and owner is Subject
            Subject.field = replacement
            pick.__code__ = first.__code__
            if initial == "raise":
                raise LookupError
            return echo_fn(self)

        def __set__(self, receiver, value):
            raise AssertionError("only reads expected")

    class Subject:
        field = Old()

    obj = Subject()
    vars(obj)["field"] = shadow
    old = weakref.ref(vars(Subject)["field"])
    if initial == "replaced":
        Subject.field = replacement
        pick.__code__ = first.__code__

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            if frame.f_code is sample.__code__:
                assert (old() is None) == (initial == "replaced")
                seen.append("use")
            else:
                assert frame.f_code is Old.__get__.__code__
                seen.append("getter")
        if event == "call" and frame.f_code is first.__code__:
            assert frame.f_locals["right"] is shadow
            assert frame.f_locals["left"] is (shadow if initial == "replaced" else old())
            seen.append("pick")

    previous = sys.getprofile()
    try:
        sys.setprofile(observe)
        answer = sample(pick, obj, replacement if reject else echo_fn)
    except LookupError as error:
        assert initial == "raise" and not seen
        error.__traceback__ = None
    except TypeError as error:
        assert reject and initial != "raise"
        assert seen == ([] if initial == "replaced" else ["getter"])
        error.__traceback__ = None
    else:
        assert not reject and initial != "raise"
        assert seen == ([] if initial == "replaced" else ["getter"]) + ["use", "pick"]
        assert answer is (shadow if initial == "replaced" else old())
        del answer
    finally:
        sys.setprofile(previous)
    assert Subject.field is replacement and obj.field is shadow
    assert pick.__code__ is first.__code__
    gc.collect()
    assert old() is None


for initial in ("installed", "raise", "replaced"):
    for reject_use in (False, True):
        check_operand_lifetime(initial, reject_use)


# Two unused results can still influence later callbacks.
def twice(pick, obj, use):
    left = pick(obj.field, use(obj.field))
    right = pick(obj.field, use(obj.field))
    return obj


def discard_twice(pick, obj, use):
    pick(obj.field, use(obj.field))
    pick(obj.field, use(obj.field))
    return obj


def check_operand_release(run, pinned):
    seen = []
    replacement = object()
    shadow = object()

    def pick(left, right):
        return right

    def first(left, right):
        return left

    original = pick.__code__

    class Old:
        restored = False

        def __get__(self, receiver, owner):
            assert receiver is obj and owner is Subject
            Subject.field = replacement
            pick.__code__ = first.__code__
            if self.restored:
                seen.append("raise")
                raise LookupError("restored")
            return echo_fn(self)

        def __set__(self, receiver, value):
            raise AssertionError("only reads expected")

        def __del__(self):
            self.restored = True
            pick.__code__ = original
            Subject.field = self
            seen.append("restore")

    class Subject:
        field = Old()

    obj = Subject()
    vars(obj)["field"] = shadow
    old = weakref.ref(vars(Subject)["field"])
    owner = old() if pinned else None

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            if frame.f_code is run.__code__:
                assert old() is not None
                seen.append("use")
            else:
                assert frame.f_code is Old.__get__.__code__
                seen.append("getter")

    previous = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = run(pick, obj, echo_fn)
    except LookupError as error:
        assert run is discard_twice and not pinned and error.args == ("restored",)
        assert seen == ["getter", "use", "restore", "raise"]
        assert vars(Subject)["field"] is replacement
        error.__traceback__ = None
    else:
        assert (run is twice or pinned) and result is obj
        if pinned:
            assert vars(Subject)["field"] is replacement
            assert seen == ["getter", "use", "use"]
            del owner
        assert seen == ["getter", "use", "use", "restore"]
        assert vars(Subject)["field"] is old()
        Subject.field = replacement
    finally:
        sys.setprofile(previous)
    gc.collect()
    assert old() is None


for runner in (twice, discard_twice):
    for pin in (False, True):
        check_operand_release(runner, pin)


# A failing final call leaves earlier results with their original identities.
def check_late_operand(aliases):
    seen = []
    retained = []
    shadow = object()

    def pick(left, right):
        return right

    def first(left, right):
        return left

    class Old:
        def __get__(self, receiver, owner):
            Subject.field = object()
            pick.__code__ = first.__code__
            return echo_fn(self)

        def __set__(self, receiver, value):
            raise AssertionError("only reads expected")

    class Subject:
        field = Old()

    obj = Subject()
    vars(obj)["field"] = shadow
    old = weakref.ref(vars(Subject)["field"])

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            if frame.f_code is sample.__code__:
                seen.append("use")
            else:
                assert frame.f_code is Old.__get__.__code__
                seen.append("getter")

    previous = sys.getprofile()
    try:
        sys.setprofile(observe)
        for _ in range(aliases + 1):
            retained.append(sample(pick, obj, echo_fn))
        retained.append(sample(pick, obj, object()))
    except TypeError as error:
        error.__traceback__ = None
    else:
        raise AssertionError("non-callable operand must fail")
    finally:
        sys.setprofile(previous)

    assert seen == ["getter"] + ["use"] * (aliases + 1)
    assert len(retained) == aliases + 1
    assert retained[0] is old() and old() is not None
    assert all(item is shadow for item in retained[1:])
    del retained[0]
    gc.collect()
    assert old() is None


for aliases in (0, 1, 31):
    check_late_operand(aliases)


# A saved identity can shadow the callee of a later invocation.
def overwrite_callee(use, obj):
    use = use(obj)
    saved = use(obj)
    return obj


def check_overwrite_callee(obj):
    seen = []

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            assert frame.f_code is overwrite_callee.__code__
            seen.append("echo")

    previous = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = overwrite_callee(echo_fn, obj)
    except TypeError as error:
        assert obj is not echo_fn
        failed = error.__traceback__.tb_next
        assert failed.tb_frame.f_code is overwrite_callee.__code__
        assert failed.tb_frame.f_locals["use"] is obj
        error.__traceback__ = None
    else:
        assert obj is result is echo_fn
    finally:
        sys.setprofile(previous)
    assert seen == ["echo"] * (2 if obj is echo_fn else 1)


check_overwrite_callee(object())
check_overwrite_callee(echo_fn)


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


if len(sys.argv) > 3:
    fields = c.PyDLL(sys.argv[3])
    get_context = fields.client_context
    get_context.argtypes, get_context.restype = [obj], ptr
    clear_context = fields.client_set_context
    clear_context.argtypes, clear_context.restype = [obj, ptr], None
    drop_context = c.pythonapi.Py_DecRef
    drop_context.argtypes, drop_context.restype = [ptr], None


def check_capture(escaping, original):
    assert sys.exception() is None
    before = sys.getrefcount(original)
    address = get_context(escaping)
    if escaping is original:
        assert address is None and sys.getrefcount(original) == before
        clear_context(escaping, None)
        assert get_context(escaping) is None
        return
    assert address == id(original)
    try:
        assert sys.getrefcount(original) == before + 1
        clear_context(escaping, None)
        assert get_context(escaping) is None and sys.getrefcount(original) == before
        assert c.cast(address, obj).value is original
    finally:
        drop_context(address)
    assert sys.getrefcount(original) == before - 1


def check_handler(case, first, second, count):
    escaping = None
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
        escaping = error
        assert case == "miss"
        assert error is original and error.__context__ is None
    except TypeError as error:
        escaping = error
        assert case in ("invalid", "nested")
        assert error.__context__ is original
    except RuntimeError as error:
        escaping = error
        assert case == "guard_error"
        assert error is replacement and error.__context__ is original
    else:
        assert case in ("success", "exact", "tuple", "later")
        assert result is (second if case == "later" else original)
    finally:
        sys.setprofile(profile)
    assert sys.exception() is None
    assert seen == [None if case == "success" else original] * count
    if len(sys.argv) > 3 and escaping is not None:
        check_capture(escaping, original)


check_handler("success", (BodyError, "field"), FamilyError, 1)
check_handler("exact", BodyError, FamilyError, 2)
check_handler("tuple", (MissError, FamilyError), FamilyError, 2)
check_handler("later", MissError, FamilyError, 3)
check_handler("miss", (), MissError, 2)
check_handler("invalid", (BodyError, "field"), FamilyError, 1)
check_handler("nested", ((MissError, FamilyError),), FamilyError, 1)
check_handler("guard_error", BodyError, FamilyError, 0)


# The value in the caught local is independent of the exception
# currently being handled by the finally suite.
def caught_local(fail, probe, target, use, cleanup, base, x):
    try:
        return fail(x)
    except probe(target) as err:
        try:
            return use(err)
        finally:
            cleanup(err)
    except probe(base) as err:
        try:
            raise
        finally:
            cleanup(err)


def check_bound_local(case):
    escaping = None
    original = BodyError()
    replacement = RuntimeError()
    x = object()
    seen = []
    cleared = []

    def failure(arg):
        if sys.exception() is None:
            assert arg is x
            raise original
        assert arg is sys.exception() is original
        raise replacement

    def observe(frame, event, fn):
        if frame.f_code is not caught_local.__code__:
            return
        if event == "c_call" and fn is echo_fn:
            seen.append((frame.f_locals.get("err"), sys.exception()))
        elif event == "return":
            cleared.append("err" not in frame.f_locals)

    first = case in ("give_back", "fail_use", "fail_cleanup")
    target = BodyError if first else MissError
    base = MissError if case == "miss" else FamilyError
    use = failure if case == "fail_use" else echo_fn
    cleanup = failure if case in ("fail_cleanup", "fail_raise") else echo_fn
    profile = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = caught_local(failure, echo_fn, target, use, cleanup, base, x)
    except BodyError as error:
        escaping = error
        assert case in ("raise", "miss")
        assert error is original and error.__context__ is None
    except RuntimeError as error:
        escaping = error
        assert case in ("fail_use", "fail_cleanup", "fail_raise")
        assert error is replacement and error.__context__ is original
    else:
        assert case == "give_back" and result is original
    finally:
        sys.setprofile(profile)
    assert sys.exception() is None
    assert cleared == [True]
    expected = [(None, original)] * (1 if first else 2)
    if first and use is echo_fn:
        expected.append((original, original))
    if case != "miss" and cleanup is echo_fn:
        expected.append((original, replacement if case == "fail_use" else original))
    assert seen == expected
    if len(sys.argv) > 3 and escaping is not None:
        check_capture(escaping, original)


for bound_case in ("give_back", "fail_use", "fail_cleanup", "raise", "fail_raise", "miss"):
    check_bound_local(bound_case)


# The handler restores the outer exception before a normal return
# reaches cleanup. A failed match leaves the second one propagating.
def layered(fail, first, second, echo, x):
    try:
        return fail(x)
    except echo(first) as outer:
        try:
            try:
                return fail(outer)
            except echo(second) as inner:
                return echo(inner)
        finally:
            echo(outer)


def layered_raise(fail, first, second, echo, x):
    try:
        return fail(x)
    except echo(first) as outer:
        try:
            try:
                return fail(outer)
            except echo(second) as inner:
                return echo(inner)
        finally:
            raise


def check_layered(function, second, matches):
    original = LookupError()
    replacement = ValueError()
    x = object()
    seen = []
    cleared = []

    def failure(arg):
        if sys.exception() is None:
            assert arg is x
            raise original
        assert arg is original is sys.exception()
        raise replacement

    def observe(frame, event, fn):
        if frame.f_code is not function.__code__:
            return
        if event == "c_call" and fn is echo_fn:
            slots = frame.f_locals
            seen.append((slots.get("outer"), slots.get("inner"), sys.exception()))
        elif event == "return":
            cleared.append("inner" not in frame.f_locals and "outer" not in frame.f_locals)

    profile = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = function(failure, LookupError, second, echo_fn, x)
    except LookupError as error:
        assert matches and function is layered_raise and error is original
    except ValueError as error:
        assert not matches and error is replacement
    else:
        assert matches and function is layered and result is replacement
    finally:
        sys.setprofile(profile)
    assert sys.exception() is None and cleared == [True]
    assert replacement.__context__ is original and original.__context__ is None
    expected = [(None, None, original), (original, None, replacement)]
    if matches:
        expected.append((original, replacement, replacement))
    if function is layered:
        expected.append((original, None, original if matches else replacement))
    assert seen == expected


for layered_function in (layered, layered_raise):
    for second_target in (ValueError, Exception, (TypeError, Exception), LookupError, ()):
        check_layered(layered_function, second_target, issubclass(ValueError, second_target))


# A fresh Palladium slot lasts for the remaining suite. Delete the
# corresponding Python local explicitly when that suite exits.
def write_local(fail, first, kind, transform, use, echo, current):
    try:
        return fail(current)
    except echo(first) as err:
        try:
            saved = echo(err)
            try:
                current = transform(saved)
                use(current)
                return echo(current)
            finally:
                del saved
        except echo(kind):
            return echo(current)


def check_write_local(site, catches, alias):
    original = LookupError()
    replacement = ValueError()
    initial = original if alias else object()
    committed = initial if site == "transform" else original
    seen = []
    final = []

    def failure(arg):
        if sys.exception() is None:
            assert arg is initial
            raise original
        assert arg is original is sys.exception()
        raise replacement

    def observe(frame, event, fn):
        if frame.f_code is not write_local.__code__:
            return
        if event == "c_call" and fn is echo_fn:
            slots = frame.f_locals
            seen.append((slots.get("err"), slots.get("saved"), slots["current"], sys.exception()))
        elif event == "return":
            slots = frame.f_locals
            final.append(("err" in slots, "saved" in slots, slots["current"]))

    target = ValueError if catches else LookupError
    transform = failure if site == "transform" else echo_fn
    use = failure if site == "use" else echo_fn
    profile = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = write_local(failure, LookupError, target, transform, use, echo_fn, initial)
    except ValueError as error:
        assert site != "success" and not catches and error is replacement
    else:
        assert (site == "success" or catches) and result is committed
    finally:
        sys.setprofile(profile)
    assert sys.exception() is None and final == [(False, False, committed)]
    assert replacement.__context__ is (None if site == "success" else original)
    expected = [(None, None, initial, original), (original, None, initial, original)]
    if site != "transform":
        expected.append((original, original, initial, original))
    if site == "success":
        expected.extend([(original, original, original, original)] * 2)
    else:
        expected.extend([(original, None, committed, replacement)] * (2 if catches else 1))
    assert seen == expected


for failure_site in ("transform", "use", "success"):
    for catches_second in (False, True):
        for initially_same in (False, True):
            check_write_local(failure_site, catches_second, initially_same)


# Remove other owners, including traceback frames, before testing
# reachability. A rejected assignment still returns the old object.
def check_displaced_slot(site):
    class Value:
        pass

    original = LookupError()
    replacement = ValueError()
    refs = []

    def fail(arg):
        if sys.exception() is None:
            refs.append(weakref.ref(arg))
            del arg
            raise original
        assert arg is original
        raise replacement

    transform = fail if site == "transform" else echo_fn
    use = fail if site == "use" else echo_fn
    result = write_local(fail, LookupError, ValueError, transform, use, echo_fn, Value())
    original.__traceback__ = None
    replacement.__traceback__ = None
    gc.collect()
    if site == "transform":
        assert refs[0]() is result
    else:
        assert result is original and refs[0]() is None
    del result
    gc.collect()
    assert refs[0]() is None


for site in ("transform", "use", "success"):
    check_displaced_slot(site)


# A lexical block retains both the previous value and an unused
# temporary. Check what the next callback can observe when the slots
# are compacted. The caller's independent pin should make them agree.
def check_store_release(lexical, pinned):
    outer = LookupError()
    replacement = ValueError()
    events = []

    class Initial:
        def __del__(self):
            replacement.__context__ = sys.exception()
            events.append("release")

    inputs = [Initial()]
    ref = weakref.ref(inputs[0])
    pins = [inputs[0]] if pinned else []

    def use(current):
        assert current is outer is sys.exception()
        events.append((ref() is not None, replacement.__context__ is outer))
        return echo_fn(current)

    def run(current, err):
        saved = echo_fn(err)
        if lexical:
            previous = current
        current = echo_fn(saved)
        if lexical:
            ignored = use(current)
        else:
            use(current)
        return echo_fn(current)

    try:
        raise outer
    except LookupError as err:
        assert run(inputs.pop(), err) is outer
        assert (ref() is not None) == pinned
        pins.clear()
        assert ref() is None
        assert replacement.__context__ is outer

    if lexical or pinned:
        assert events == [(True, False), "release"]
    else:
        assert events == ["release", (False, True)]


for keep_shadowed in (False, True):
    for keep_owner in (False, True):
        check_store_release(keep_shadowed, keep_owner)


# Follow the original exception after removing the final context edge.
# Discard tracebacks to keep unrelated frame cycles out of this check.
def retain_context():
    def fail(arg):
        raise BodyError()

    def cleanup(arg):
        raise RuntimeError()

    try:
        caught_local(fail, echo_fn, BodyError, echo_fn, cleanup, FamilyError, object())
    except RuntimeError as error:
        escaping = error
    else:
        raise AssertionError("cleanup failed to replace the result")
    escaping.__traceback__ = None
    escaping.__context__.__traceback__ = None
    saved = weakref.ref(escaping.__context__)
    address = get_context(escaping)
    assert address == id(saved())
    clear_context(escaping, None)
    assert get_context(escaping) is None
    return address, saved


if len(sys.argv) > 3:
    address, saved = retain_context()
    try:
        gc.collect()
        assert saved() is not None and id(saved()) == address
    finally:
        drop_context(address)
    gc.collect()
    assert saved() is None


# Rebinding a caught local does not change the active exception.
# The manager stores two ordinary callables, with no descriptor binding.
def rebound_local(fail, kind, manager, echo):
    try:
        return fail(manager)
    except kind as err:
        try:
            with manager as err:
                raise
            return echo(err)
        finally:
            echo(err)


def check_rebound_local(suppress, nested):
    events = []
    seen = []
    cleared = []
    replacement = object()

    class Marker(Exception):
        def __bool__(self):
            assert self is sys.exception() is original
            return suppress

    original = Marker()

    class Enter:
        def __call__(self):
            assert sys.exception() is original
            return echo_fn(replacement)

    class Exit:
        def __call__(self, kind, error, tb):
            assert kind is Marker and error is sys.exception() is original
            assert tb is error.__traceback__
            return echo_fn(error)

    class Manager:
        __enter__ = Enter()
        __exit__ = Exit()

    manager = Manager()

    def failure(arg):
        assert arg is manager and sys.exception() is None
        raise original

    def observe(frame, event, fn):
        if fn is relay:
            events.append(event)
        elif event == "c_call" and fn is echo_fn:
            events.append("echo")
            assert sys.exception() is original
            if frame.f_code is Enter.__call__.__code__:
                seen.append(replacement)
            elif frame.f_code is Exit.__call__.__code__:
                seen.append(frame.f_locals["error"])
            else:
                assert frame.f_code is rebound_local.__code__
                seen.append(frame.f_locals["err"])
        elif event == "return" and frame.f_code is rebound_local.__code__:
            cleared.append("err" not in frame.f_locals)

    def thunk():
        return rebound_local(failure, Marker, manager, echo_fn)

    profile = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = relay(thunk) if nested else thunk()
    except Marker as error:
        assert not suppress and error is original and error.__context__ is None
    else:
        assert suppress and result is replacement
    finally:
        sys.setprofile(profile)
    assert sys.exception() is None
    assert cleared == [True]
    assert seen == [replacement, original] + [replacement] * (2 if suppress else 1)
    expected = ["echo"] * len(seen)
    if nested:
        expected = ["c_call", *expected, "c_return" if suppress else "c_exception"]
    assert events == expected


for via_relay in (False, True):
    check_rebound_local(False, via_relay)
    check_rebound_local(True, via_relay)


# A selected native reader can report an empty slot without an error.
def inspect_current(reader):
    return reader()


def check_reader(read):
    outer = ValueError()
    inner = IndexError()
    marker = object()
    assert inspect_current(read) is None
    try:
        raise outer
    except ValueError:
        before = sys.getrefcount(outer)
        for _ in range(12):
            assert inspect_current(read) is outer
        assert sys.getrefcount(outer) == before
        assert inspect_current(lambda: marker) is marker
        assert inspect_current(read) is outer

        def fail():
            raise inner

        try:
            inspect_current(fail)
        except IndexError as caught:
            assert inspect_current(read) is caught is inner
            assert caught.__context__ is outer
        else:
            raise AssertionError("replacement reader did not raise")
        assert inspect_current(read) is outer
    assert inspect_current(read) is None


check_reader(sys.exception)
if len(sys.argv) > 2:
    get_handled = c.PyDLL(sys.argv[2]).client_get_handled
    get_handled.argtypes, get_handled.restype = [], ptr
    release = c.pythonapi.Py_DecRef
    release.argtypes, release.restype = [ptr], None

    def read_handled():
        address = get_handled()
        if address is None:
            return None
        try:
            return c.cast(address, obj).value
        finally:
            release(address)

    check_reader(read_handled)


def observe_work(work, inspect_current, reader, cleanup):
    try:
        try:
            return work()
        except:
            return inspect_current(reader)
    finally:
        inspect_current(cleanup)


def replace_work(work, inspect_current, reader, cleanup):
    try:
        try:
            return work()
        except:
            return inspect_current(reader)
    finally:
        return inspect_current(cleanup)


def check_reader_cleanup(read):
    caught, outer = ValueError(), IndexError()
    marker = object()
    seen = []

    def inspect_call(fn):
        seen.append((fn, read()))
        return inspect_current(fn)

    def fail():
        raise caught

    def success():
        return marker

    assert replace_work(fail, inspect_call, read, read) is None
    assert seen == [(read, caught), (read, None)]
    try:
        raise outer
    except IndexError:
        seen.clear()
        assert observe_work(fail, inspect_call, read, read) is caught
        assert seen == [(read, caught), (read, outer)]
        seen.clear()
        assert replace_work(fail, inspect_call, read, read) is outer
        assert seen == [(read, caught), (read, outer)]
        seen.clear()
        assert replace_work(fail, inspect_call, fail, read) is caught
        assert seen == [(fail, caught), (read, caught)]
        seen.clear()
        try:
            observe_work(fail, inspect_call, fail, read)
        except ValueError as error:
            assert error is caught
        else:
            raise AssertionError("a discarded cleanup read suppressed an exception")
        assert seen == [(fail, caught), (read, caught)]
        assert read() is outer
        seen.clear()
        assert observe_work(success, inspect_call, fail, read) is marker
        assert seen == [(read, outer)]
        seen.clear()
        try:
            observe_work(fail, inspect_call, read, fail)
        except ValueError as error:
            assert error is caught
        else:
            raise AssertionError("a failing cleanup returned normally")
        assert seen == [(read, caught), (fail, outer)]
        assert read() is outer
    assert read() is None


check_reader_cleanup(sys.exception)
if len(sys.argv) > 2:
    check_reader_cleanup(read_handled)


def probe_manager(manager, work, seen):
    with manager as seen:
        return work()
    return seen


def check_probe_manager(read, verdict, normal, nested):
    calls = []
    failure = LookupError()

    class Outer(Exception):
        def __bool__(self):
            raise AssertionError("normal exit checked the truth of the result")

    def check(receiver, active):
        assert receiver is active is old
        calls.append("truth")
        if verdict == "active":
            return active
        if verdict == "raise":
            raise old
        if verdict is None:
            raise failure
        return verdict

    class Marker(Exception):
        def __bool__(self):
            return check(self, read())

    outer, old = Outer(), Marker()

    class Enter:
        def __call__(self):
            calls.append("enter")
            active = read()
            assert active is outer
            return active

    class Exit:
        def __call__(self, kind, value, tb):
            calls.append("exit")
            active = read()
            if normal:
                assert kind is value is tb is None and active is outer
            else:
                assert kind is Marker and tb is old.__traceback__
                assert active is value is old
            return active

    class Manager:
        __enter__ = Enter()
        __exit__ = Exit()

    def work():
        calls.append("work")
        if normal:
            return read()
        raise old

    def invoke():
        assert read() is outer
        return probe_manager(Manager(), work, outer if normal else old)

    try:
        raise old
    except Marker:
        try:
            raise outer
        except Outer:
            try:
                result = relay(invoke) if nested else invoke()
            except Marker as error:
                assert not normal and verdict in (False, "raise") and error is old
            except TypeError as error:
                assert not normal and verdict == "active"
                assert error.__context__ is old
            except LookupError as error:
                assert not normal and verdict is None and error is failure
                assert error.__context__ is old
            else:
                assert (normal or verdict is True) and result is outer
            assert read() is outer
        assert read() is old
    assert read() is None
    assert calls == ["enter", "work", "exit"] + ([] if normal else ["truth"])


for getter in [sys.exception] + ([read_handled] if len(sys.argv) > 2 else []):
    for via_relay in (False, True):
        for decision in (False, True, "active", "raise", None):
            check_probe_manager(getter, decision, False, via_relay)
        check_probe_manager(getter, None, True, via_relay)


# Calling a global alias of getattr must keep the original callable
# alive while computing the name or the eager default argument.
def read_dynamic(x, fetch):
    return target(x, fetch())


def read_default(x, make_default, key):
    return target(x, key, make_default())


def read_nested(x, fetch):
    return target(target(x, fetch()), target(x, fetch()))


def read_both_as_builtin(x, fetch):
    return target(getattr(x, fetch()), getattr(x, fetch()))


def read_alias(x, key):
    return target(x, key, x)


def check_getattr():
    global target
    events = []
    trigger = "".join(["trig", "ger"])
    failure = None

    def shadow(receiver, name):
        assert receiver is x
        events.append("shadow")
        return echo_fn(name)

    class Subject:
        @property
        def trigger(self):
            global target
            events.append("getter")
            target = shadow
            if failure is not None:
                raise failure
            return echo_fn(self)

    x = Subject()

    def fetch():
        assert x.trigger is x
        return echo_fn(answer)

    for answer in (trigger, x):
        target = getattr
        events.clear()
        if answer is trigger:
            assert read_dynamic(x, fetch) is x
            assert events == ["getter", "getter"]
        else:
            try:
                read_dynamic(x, fetch)
            except TypeError:
                assert events == ["getter"]
            else:
                raise AssertionError("getattr accepted a non-string name")
        assert target is shadow
        events.clear()
        assert read_dynamic(x, fetch) is answer
        assert events == ["getter", "shadow"]

        target = getattr
        events.clear()
        if answer is trigger:
            assert read_nested(x, fetch) is x
            assert events == ["getter", "getter", "getter", "shadow", "getter"]
            target = getattr
            events.clear()
            try:
                read_both_as_builtin(x, fetch)
            except TypeError:
                assert events == ["getter"] * 4
            else:
                raise AssertionError("the second call must see the new target")
        else:
            try:
                read_nested(x, fetch)
            except TypeError:
                assert events == ["getter"]
            else:
                raise AssertionError("an invalid inner name did not abort the call")

        for key in (trigger, "target", x):
            target = getattr
            events.clear()
            try:
                result = read_default(x, fetch, key)
            except TypeError:
                assert key is x
            else:
                assert key is not x
                assert result is (x if key is trigger else answer)
            assert target is shadow
            assert events == ["getter"] * (2 if key is trigger else 1)

    # Only errors produced by attribute lookup itself are candidates
    # for suppression. Evaluating the default can raise the same error.
    for failure in (AttributeError(), ValueError()):
        for client, args in [(read_dynamic, (x, fetch)),
                             (read_nested, (x, fetch)),
                             (read_default, (x, fetch, "target")),
                             (read_alias, (x, trigger))]:
            target = getattr
            events.clear()
            suppressed = client is read_alias and isinstance(failure, AttributeError)
            try:
                result = client(*args)
            except Exception as error:
                assert not suppressed and error is failure
            else:
                assert suppressed and result is x
            assert target is shadow and events == ["getter"]
    del target


check_getattr()


def read_twice(pick, read, x):
    return pick(read(x, "field"), read(x, "field"))


def check_read_twice(first, alias, initial):
    events = []
    replacement, shadow, failure = object(), object(), LookupError()

    class Slot:
        def __get__(self, receiver, owner):
            assert receiver is x and owner is Subject
            events.append("getter")
            Subject.field = replacement
            if initial == "raise":
                raise failure
            return echo_fn(self)

        def __set__(self, receiver, value):
            raise AssertionError("only reads expected")

    class Subject:
        field = Slot()

    x = Subject()
    vars(x)["field"] = shadow
    old = weakref.ref(vars(Subject)["field"])
    if initial == "replaced":
        Subject.field = replacement

    def pick(a, b):
        if not alias:
            assert b is shadow
            assert a is (shadow if initial == "replaced" else old())
        events.append("pick")
        return a if first else b

    def observe(frame, event, fn):
        if event == "c_call" and fn is echo_fn:
            assert frame.f_code is Slot.__get__.__code__
            events.append("echo")

    previous = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = read_twice(pick, pick if alias else getattr, x)
    except LookupError as error:
        assert not alias and initial == "raise" and error is failure
        assert events == ["getter"]
        # The graph models no traceback root.
        error.__traceback__ = None
    else:
        if alias:
            assert events == ["pick"] * 3
            name = next(v for v in read_twice.__code__.co_consts if v == "field")
            assert result is (x if first else name)
        else:
            assert initial != "raise"
            assert events == ([] if initial == "replaced" else ["getter", "echo"]) + ["pick"]
            assert result is (old() if first and initial == "installed" else shadow)
        del result
    finally:
        sys.setprofile(previous)

    assert vars(x)["field"] is shadow
    gc.collect()
    if alias and initial != "replaced":
        assert old() is vars(Subject)["field"]
    else:
        assert vars(Subject)["field"] is replacement and old() is None


for initial_state in ("installed", "raise", "replaced"):
    for returns_first in (True, False):
        for same_callable in (True, False):
            check_read_twice(returns_first, same_callable, initial_state)


def check_read_errors():
    events = []
    replacement = object()

    class Slot:
        def __get__(self, receiver, owner):
            assert receiver is x and owner is Subject
            Subject.field = replacement
            result = echo_fn(self)
            events.append("echo")
            return result

        def __set__(self, receiver, value):
            raise AssertionError("only reads expected")

    class Subject:
        pass

    x = Subject()
    vars(x)["field"] = object()
    for pick, read, expected in (
        (getattr, getattr, ["echo"]),  # The instance value is not a name.
        (echo_fn, getattr, ["echo"]),   # The picker requires one argument.
        (getattr, echo_fn, []),         # Wrong arity on the first read.
    ):
        Subject.field = Slot()
        old = weakref.ref(vars(Subject)["field"])
        events.clear()
        try:
            read_twice(pick, read, x)
        except TypeError as error:
            error.__traceback__ = None
        else:
            raise AssertionError("expected a name or arity error")
        gc.collect()
        assert events == expected
        if expected:
            assert vars(Subject)["field"] is replacement and old() is None
        else:
            assert vars(Subject)["field"] is old()


check_read_errors()


def eager_read(read, x, key, make):
    return read(x, key, make(x, "field"))


def check_eager_read(probe, name, failure, rebound=False):
    events = []
    replacement, shadow = object(), object()

    class Slot:
        def __get__(self, receiver, owner):
            if self is x:
                # Calling the unbound getter as the outer callable.
                assert rebound and receiver is key and owner is old()
                events.append("rebound")
            else:
                assert self is old() and receiver is x and owner is Subject
                events.append("getter")
                Subject.field = replacement
                if failure is not None:
                    raise failure
            return echo_fn(self)

        def __set__(self, receiver, value):
            raise AssertionError("only reads expected")

    class Subject:
        field = Slot()

    def first(a, b):
        assert a is x and b == "field"
        events.append("make")
        return a

    def observe(frame, event, fn):
        if event == "c_call":
            if frame.f_code is eager_read.__code__ and fn is getattr:
                events.append("builtin")
            elif fn is echo_fn:
                assert frame.f_code is Slot.__get__.__code__
                events.append("echo")

    x = Subject()
    vars(x)["field"] = shadow
    old = weakref.ref(vars(Subject)["field"])
    key = x if name == "invalid" else name
    read = Slot.__get__ if rebound else getattr
    make = getattr if probe else first
    getter_events = ["getter"] if failure is not None else ["getter", "echo"]
    expected = ["builtin", *getter_events] if probe else ["make"]
    aborted = probe and failure is not None
    caught = name == "field" and not probe and isinstance(failure, AttributeError)
    if not aborted:
        if rebound:
            expected += ["rebound", "echo"]
        else:
            expected.append("builtin")
            if name == "field" and not probe:
                expected += getter_events

    previous = sys.getprofile()
    try:
        sys.setprofile(observe)
        result = eager_read(read, x, key, make)
    except (AttributeError, ValueError) as error:
        assert error is failure and not caught and (aborted or name == "field")
    except TypeError:
        assert name == "invalid" and not aborted
    else:
        assert not aborted and name != "invalid"
        if rebound or caught:
            assert result is x
        elif name == "field":
            assert failure is None and result is (shadow if probe else old())
        else:
            assert result is (old() if probe else x)
        del result
    finally:
        sys.setprofile(previous)
        if failure is not None:
            failure.__traceback__ = None

    assert events == expected
    gc.collect()
    assert vars(x)["field"] is shadow
    if "getter" in expected:
        assert vars(Subject)["field"] is replacement and old() is None
    else:
        assert vars(Subject)["field"] is old()


class MissingField(AttributeError):
    pass


for field_name in ("field", "target", "invalid"):
    for lookup_default in (True, False):
        for getter_error in (None, MissingField(), ValueError()):
            check_eager_read(lookup_default, field_name, getter_error)
check_eager_read(True, "target", None, rebound=True)


def watch_read(test, x, keep, first, visit):
    # The third local is intentionally unread. It can keep a
    # descriptor alive while the second operand is evaluated.
    return first(test(x, "field"), visit(x.field))


def check_watch_read(test, pinned, *, presence=None):
    if presence is None:
        presence = test is hasattr
    events = []
    before, after = object(), object()

    class Slot:
        def __get__(self, receiver, owner):
            assert self is old() and receiver is x and owner is Subject
            events.append("read")
            owner.field = after
            return self

        def __set__(self, receiver, value):
            raise AssertionError("the receiver's instance field is shadowed")

        def __del__(self):
            events.append("release")
            x.field = after

    class Subject:
        field = Slot()

    def visit(value):
        events.append("visit")
        assert value is (after if immediate else before)
        return echo_fn(value)

    def first(left, right):
        assert right is (after if immediate else before)
        assert left is (True if presence else old())
        events.append("first")
        return left

    x = Subject()
    vars(x)["field"] = before
    old = weakref.ref(vars(Subject)["field"])
    immediate = presence and not pinned
    result = watch_read(test, x, old() if pinned else x, first, visit)
    if presence:
        assert result is True and old() is None
    else:
        assert result is old() and vars(x)["field"] is before
        del result

    assert old() is None and vars(x)["field"] is after
    if immediate:
        assert events == ["read", "release", "visit", "first"]
    else:
        assert events == ["read", "visit", "first", "release"]


for lookup_operation in (getattr, hasattr):
    for keep_alive in (True, False):
        check_watch_read(lookup_operation, keep_alive)

if len(sys.argv) > 5:
    # PairFrame.use forwards the original loans in a new order. A
    # value named 'test' is not necessarily the builtin, and the
    # checked C path requires evidence of a string name.
    has_checked = c.PyDLL(sys.argv[4]).client_has_attr_checked
    has_checked.argtypes, has_checked.restype = [obj, obj], c.c_int
    get_bool = c.PyDLL(sys.argv[5]).client_constant
    get_bool.argtypes, get_bool.restype = [c.c_uint], obj
    choices = []

    def guarded(test, x, name):
        if test is hasattr and type(name) is str:
            choices.append("checked")
            status = has_checked(x, name)
            assert status in (0, 1)
            choices.append("box")
            return get_bool(2 if status else 1)
        choices.append("ordinary")
        return test(x, name)

    def use(name, test, keep, x):
        return guarded(test, x, name)

    bad_field = RuntimeError("getter failed")

    class PairInput:
        @property
        def present(self):
            return self

        @property
        def broken(self):
            raise bad_field

    receiver = PairInput()
    assert use("present", hasattr, receiver, receiver) is True
    assert use("absent", hasattr, receiver, receiver) is False
    assert use("present", getattr, receiver, receiver) is receiver
    assert choices == ["checked", "box", "checked", "box", "ordinary"]
    choices.clear()
    try:
        use("broken", hasattr, receiver, receiver)
    except RuntimeError as error:
        assert error is bad_field
    else:
        raise AssertionError("checked lookup hid the getter error")
    assert choices == ["checked"]
    try:
        use(receiver, hasattr, receiver, receiver)
    except TypeError:
        pass
    else:
        raise AssertionError("a non-string bypassed the ordinary call")
    assert choices == ["checked", "ordinary"]

    def checked_presence(x, name):
        return guarded(hasattr, x, name)

    for keep_alive in (True, False):
        choices.clear()
        check_watch_read(checked_presence, keep_alive, presence=True)
        assert choices == ["checked", "box"]


def check_failed_read(test, failure):
    """A matching failure permits later operands after the class update."""
    events = []
    old_value, new_value = object(), object()

    class Slot:
        def __get__(self, receiver, owner):
            assert receiver is x and owner is Subject
            events.append("getter")
            owner.field = new_value
            raise failure

        def __set__(self, receiver, value):
            raise AssertionError("instance value must stay shadowed")

    class Subject:
        field = Slot()

    def visit(value):
        assert value is old_value
        events.append("visit")
        return echo_fn(value)

    def first(left, right):
        assert left is False and right is old_value
        events.append("first")
        return left

    x = Subject()
    vars(x)["field"] = old_value
    keep = vars(Subject)["field"]
    if isinstance(failure, AttributeError):
        assert watch_read(test, x, keep, first, visit) is False
        assert events == ["getter", "visit", "first"]
    else:
        try:
            watch_read(test, x, keep, first, visit)
        except RuntimeError as caught:
            assert caught is failure
        else:
            raise AssertionError("expected the descriptor's original exception")
        assert events == ["getter"]
    assert Subject.field is new_value and x.field is old_value


for error_kind in (AttributeError, RuntimeError):
    check_failed_read(hasattr, error_kind("field"))
    if len(sys.argv) > 5:
        choices.clear()
        check_failed_read(checked_presence, error_kind("field"))
        assert choices == (["checked", "box"] if error_kind is AttributeError else ["checked"])

reader_type = fn("inspect_reader_type", obj, c.c_int)


def check_custom_slots(test):
    calls = []
    found = object()
    missing = AttributeError("field")
    failure = RuntimeError("callback failed")

    class Name(str):
        def __call__(self):
            calls.append(self)
            if len(calls) == 1:
                return found
            if len(calls) == 2:
                raise missing
            raise failure

    assert Name.__flags__ & (1 << 28)  # Py_TPFLAGS_UNICODE_SUBCLASS
    assert not Name.__flags__ & (1 << 11)  # Py_TPFLAGS_HAVE_VECTORCALL
    x = reader_type(0)()
    name = Name("field")
    count = sys.getrefcount(name)
    retained = getattr(x, name)
    assert retained is name and sys.getrefcount(name) == count + 1
    del retained
    assert test(x, name) is True
    assert sys.getrefcount(name) == count and not calls

    x = reader_type(1)()
    assert test(x, name) is True
    assert test(x, name) is False
    try:
        test(x, name)
    except RuntimeError as error:
        assert error is failure
    else:
        raise AssertionError("the optional lookup suppressed a non-matching exception")
    assert len(calls) == 3 and all(arg is name for arg in calls)


check_custom_slots(hasattr)
if len(sys.argv) > 5:
    def checked_custom(x, name):
        # Python-level isinstance alone could be fooled by __class__.
        assert issubclass(type(name), str)
        # Avoid an extra _as_parameter_ lookup by ctypes.
        status = has_checked(obj(x), obj(name))
        assert status in (0, 1)
        return get_bool(2 if status else 1)

    check_custom_slots(checked_custom)


def check_callable_name(test, failure, route):
    """Repeated lookup reflects mutation even when the first call failed."""
    events = []
    old, replacement = object(), object()

    class Reader(reader_type(1)):
        pass

    def mutate():
        Reader.field = replacement
        Reader.__getattribute__ = object.__getattribute__
        raise failure

    def shadow(*args):
        raise AssertionError("an implicit call consulted the instance dictionary")

    class Name(str):
        def __call__(self):
            events.append("name")
            assert self is name
            mutate()

    class Descriptor:
        def __get__(self, instance, owner):
            events.append("get")
            assert instance is name and owner is Name
            if route == "getter":
                mutate()

            def invoke():
                events.append("bound")
                mutate()

            return invoke

    if route == "direct":
        expected = ["name"]
    else:
        Name.__call__ = Descriptor()
        expected = ["get"] if route == "getter" else ["get", "bound"]

    def first(left, right):
        assert left is False and right is old
        events.append("first")
        return left

    def visit(value):
        assert value is old
        events.append("visit")
        return value

    def run(test, x, name, first, visit):
        return first(test(x, name), visit(x.field))

    name = Name("field")
    name.__call__ = shadow
    assert name.__call__ is shadow and not events
    assert name == "field" and type(name) is not str
    assert Name.__flags__ & (1 << 28) and not Name.__flags__ & (1 << 11)
    Reader.field = name
    receiver = Reader()
    receiver.field = old
    if isinstance(failure, AttributeError):
        assert run(test, receiver, name, first, visit) is False
        assert events == expected + ["visit", "first"]
    else:
        try:
            run(test, receiver, name, first, visit)
        except RuntimeError as err:
            assert err is failure
        else:
            raise AssertionError("the caller did not propagate its argument failure")
        assert events == expected
    assert Reader.field is replacement and receiver.field is old


for error_kind in (AttributeError, RuntimeError):
    for route in ("direct", "bound", "getter"):
        check_callable_name(hasattr, error_kind("field"), route)
        if len(sys.argv) > 5:
            check_callable_name(checked_custom, error_kind("field"), route)


def check_positional_call(test):
    """A slot prepends the receiver to the exact positional tuple."""
    calls = []

    class Target(str):
        def __call__(self, *received):
            assert self is target and len(received) == len(args)
            assert all(x is y for x, y in zip(received, args))
            calls.append(len(received))
            if failure is not None:
                raise failure
            return received[-1] if received else self

    class Trigger(str):
        def __call__(self):
            result = target(*args)
            assert result is (args[-1] if args else target)
            return result

    target = Target("field")
    target.__call__ = None
    trigger = Trigger("invoke")
    receiver = reader_type(1)()
    assert target.__call__ is None
    assert not Target.__flags__ & (1 << 11)

    # A five-pointer buffer holds the receiver plus four arguments.
    # Alias the receiver and repeat another argument across the cutoff.
    for count in (0, 1, 3, 4, 5, 6, 32):
        shared = object()
        args = tuple(target if i % 4 == 0 else shared if i % 4 == 1 else object()
                     for i in range(count))
        for failure in (None, AttributeError("absent"), RuntimeError("failed")):
            calls.clear()
            refs = sys.getrefcount(target), sys.getrefcount(shared)
            try:
                seen = test(receiver, trigger)
            except RuntimeError as error:
                assert error is failure
            else:
                assert not isinstance(failure, RuntimeError)
                assert seen is (failure is None)
            assert calls == [count]
            if failure is not None:
                failure.__traceback__ = None
            assert refs == (sys.getrefcount(target), sys.getrefcount(shared))


check_positional_call(hasattr)
if len(sys.argv) > 5:
    check_positional_call(checked_custom)
