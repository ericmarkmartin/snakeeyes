"""Invoke actual callables with flat values and a separate names tuple."""
import ctypes as c
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
p, obj, size = c.c_void_p, c.py_object, c.c_size_t
offset = 1 << 63


def bind(name, *args, returns=obj):
    f = getattr(lib, "client_" + name)
    f.restype, f.argtypes = returns, args
    return f


nargs = bind("nargs", size, returns=c.c_ssize_t)
direct = bind("direct", obj, c.POINTER(p), size, p)
method = bind("method", obj, c.POINTER(p), size, p)
packed = bind("packed", obj, obj, p)
one = bind("one", obj, obj)
method_zero = bind("method_zero", obj, obj)
for n in (0, 1, 2, 11, offset - 1):
    assert nargs(n) == nargs(n | offset) == n


def call(entry, target, positional, keywords=(), flag=True):
    names = tuple(k for k, _ in keywords)
    values = positional + tuple(v for _, v in keywords)
    # Only the direct caller provides an extra cell before args[0].
    extra = int(entry is direct and flag)
    scratch = object()
    saved = [id(scratch)] * extra + list(map(id, values))
    storage = (p * len(saved))(*saved)
    args = c.cast(c.byref(storage, extra * c.sizeof(p)), c.POINTER(p))
    try:
        return entry(target, args if saved else None,
                     len(positional) | (offset if flag else 0), id(names) if names else None)
    finally:
        assert list(storage) == saved


events = []


class Failure(Exception):
    pass


def capture(*args, **keywords):
    events.append((args, tuple(keywords.items())))
    return keywords["second"] if keywords else args


class Box:
    def identity(self):
        return self

    def record(self, *args, **kw):
        return capture(self, *args, **kw)

    def fail(self):
        raise Failure(self)

    @property
    def broken(self):
        raise Failure("lookup")

    @property
    def custom(self):
        assert method_zero("identity", self) is self
        return capture

    @staticmethod
    def static(*args):
        return args

    @classmethod
    def cls(owner):
        return owner

    def __call__(self, *args, **kw):
        return self.record(*args, **kw)


def expect(error, arg, fn, *args):
    try:
        fn(*args)
    except error as exc:
        assert exc.args == (arg,)
        return
    raise AssertionError("exception was swallowed")


box = Box()
value = object()
keywords = (("first", box), ("second", value))
for flag in (False, True):
    assert call(direct, capture, (), (), flag) == ()
    assert call(direct, capture, (), keywords, flag) is value
    assert events[-1] == ((), keywords)
    for f in (box.record, box):
        assert call(direct, f, (value,), keywords, flag) is value
        assert events[-1] == ((box, value), keywords)
    assert call(method, "record", (box, value), keywords, flag) is value
    assert events[-1] == ((box, value), keywords)
    assert call(method, "custom", (box, value), (), flag) == (value,)
    assert call(method, "static", (box, value), (), flag) == (value,)
    assert call(method, "cls", (box,), (), flag) is Box
    expect(Failure, box, call, direct, box.fail, (), (), flag)
    expect(Failure, box, call, method, "fail", (box,), (), flag)
    expect(Failure, "lookup", call, method, "broken", (box,), (), flag)

assert one(box.record, value) == (box, value)
assert method_zero("identity", box) is box
expect(Failure, box, method_zero, "fail", box)
assert packed(capture, (value,), None) == (value,)
empty, kw = {}, dict(keywords)
assert packed(capture, (), id(empty)) == ()
assert packed(capture, (value,), id(kw)) is value
assert events[-1] == ((value,), keywords)
try:
    call(direct, object(), (value,), keywords)
except TypeError:
    pass
else:
    raise AssertionError("called a non-callable object")


def check_method_projection(mode, flag):
    trace = []
    marker = object()
    fault = RuntimeError(mode)

    def shared(*args, **kw):
        trace.append(("call", args, tuple(kw.items())))
        if mode == "function":
            raise fault
        if kw:
            return kw["token"]
        return args[0] if args else marker

    class Replace:
        def __get__(self, target, owner):
            trace.append("bind")
            owner.run = shared
            if mode == "getter":
                raise fault
            return shared

        def __set__(self, target, value):
            raise AssertionError("unexpected setter")

        def __del__(self):
            trace.append("release descriptor")

    class Receiver:
        run = Replace()

    target = Receiver()
    if mode == "data":
        target.__dict__["run"] = shared
    kw = (("token", marker),)
    try:
        result = call(method, "run", (target, marker), kw, flag)
    except RuntimeError as error:
        assert mode in {"getter", "function"} and error is fault
        # A getter's traceback can retain the descriptor.
        error.__traceback__ = None
        expected = ["bind", "release descriptor"]
        if mode == "function":
            expected.append(("call", (marker,), kw))
        assert trace == expected, trace
        return

    assert mode in {"success", "data"} and result is marker
    assert trace == ["bind", "release descriptor", ("call", (marker,), kw)], trace
    assert call(method, "run", (target, marker), kw, flag) is marker
    expected = (marker,) if mode == "data" else (target, marker)
    assert trace[-1] == ("call", expected, kw)

    class Ordinary:
        run = shared

    direct_target = Ordinary()
    shadow = Ordinary()
    shadow.run = shared
    assert method_zero("run", direct_target) is direct_target
    assert method_zero("run", shadow) is marker
    assert trace[-2:] == [("call", (direct_target,), ()), ("call", (), ())]


for projection_mode in "success", "data", "getter", "function":
    for projection_flag in False, True:
        check_method_projection(projection_mode, projection_flag)


def check_packed_cleanup(raising, count):
    """A pending error and a returned alias must both survive reentry."""
    log = []
    marker = object()
    fault = RuntimeError("callback")
    args = (marker,) * count

    class Keywords(dict):
        def __len__(self):
            raise AssertionError("the inline counter bypasses __len__")

        def items(self):
            raise AssertionError("the unpack helper uses the stored entries")

    class Temporary:
        def __del__(self):
            log.append("release")
            log.append(packed(reenter, (), id(source)) is marker)

    def reenter(**kw):
        log.append(tuple(kw))
        return kw["after"]

    source = Keywords(first=marker, last=Temporary(), repeat=marker)
    saved = weakref.ref(source["last"])

    def outer(*positional, **kw):
        assert positional == args
        assert tuple(kw) == ("first", "last", "repeat")
        assert kw["first"] is kw["repeat"] is marker
        assert kw["last"] is saved()
        source.clear()
        source["after"] = marker
        kw.clear()
        # Neither dictionary owns this object now. The temporary flat
        # argument array still keeps it alive through this callback.
        assert saved() is not None
        log.append("raising" if raising else "returning")
        if raising:
            raise fault
        return marker

    try:
        result = packed(outer, args, id(source))
    except RuntimeError as error:
        assert raising and error is fault
        error.__traceback__ = None
    else:
        assert not raising and result is marker
    assert saved() is None
    assert log == ["raising" if raising else "returning", "release", ("after",), True], log


for fails in False, True:
    for positions in 0, 1, 6:
        check_packed_cleanup(fails, positions)


def check_invalid_keywords():
    marker = object()
    args = (marker, marker)
    invalid = {"key": marker, 1: marker}
    before = sys.getrefcount(marker)
    calls_before = len(events)
    try:
        packed(capture, args, id(invalid))
    except TypeError as error:
        assert "keywords must be strings" in str(error)
        error.__traceback__ = None
    else:
        raise AssertionError("unpacking accepted a non-string keyword")
    assert len(events) == calls_before
    assert sys.getrefcount(marker) == before


check_invalid_keywords()


def check_keyword_holes(bad_index):
    """The sparse dict cursor and the dense output index differ."""
    marker = object()
    bad = object()

    class Key(str):
        def __str__(self):
            raise AssertionError("unpacking must preserve the key object")

    names = [Key(s) for s in ("first", "second", "third")]
    if bad_index is not None:
        names[bad_index] = bad
    source = {}
    for i, name in enumerate(names):
        source[i] = None
        source[name] = marker
    for i in range(len(names)):
        del source[i]
    args = (marker,) * 3
    calls = []

    def record(*pos, **kw):
        assert pos == args
        assert len(kw) == len(names)
        assert all(key is name for key, name in zip(kw, names))
        assert all(value is marker for value in kw.values())
        calls.append(True)
        return pos[1]

    def counts():
        return tuple(sys.getrefcount(x) for x in [marker, *names])

    before = counts()
    try:
        result = packed(record, args, id(source))
    except TypeError as error:
        assert bad_index is not None and str(error) == "keywords must be strings"
        error.__traceback__ = None
    else:
        assert bad_index is None and result is marker
        del result
    assert calls == ([True] if bad_index is None else [])
    assert counts() == before


for invalid_at in None, 0, 1, 2:
    check_keyword_holes(invalid_at)
