"""Ordered codec search, cache behavior, error propagation and re-entry."""
import codecs
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])
obj, text, status = c.py_object, c.c_char_p, c.c_int


def bind(name, result, *args):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = args
    fn.restype = result
    return fn


def fails(cls, fn, *args):
    try:
        fn(*args)
    except cls as exc:
        return exc
    raise AssertionError((fn, args))


register = bind("register", status, obj)
unregister = bind("unregister", status, obj)
known = bind("known", status, text)
encoder = bind("encoder", obj, text)
decoder = bind("decoder", obj, text)
inc_encoder = bind("incremental_encoder", obj, text, text)
inc_decoder = bind("incremental_decoder", obj, text, text)
reader = bind("reader", obj, text, obj, text)
writer = bind("writer", obj, text, obj, text)
encode = bind("encode", obj, obj, text, text)
decode = bind("decode", obj, obj, text, text)
register_error = bind("register_error", status, text, obj)
lookup_error = bind("lookup_error", obj, text)
install = bind("install", obj, text, obj)

assert known(b"!!UTF- 8?!") == 1
assert known(b"does-not-exist-snakeeyes") == 0
assert encode("🐍", b"UTF-8", None) == "🐍".encode()
assert decode(b"a\xff", b"utf_8", b"replace") == "a\ufffd"
assert inc_decoder(b"utf-8", None).decode(b"\xc3") == ""
fails(TypeError, register, 42)

events = []
token = object()
stream = object()


def capture(tag, convert=False):
    def invoke(*args):
        events.append((tag, *args))
        # Generic conversion only checks that the result is a pair.
        return (token, object()) if convert else token

    return invoke


info = codecs.CodecInfo(
    encode=capture("encode", True), decode=capture("decode", True),
    incrementalencoder=capture("inc-enc"), incrementaldecoder=capture("inc-dec"),
    streamreader=capture("read"), streamwriter=capture("write"),
    name="snakeeyes.codec",
)


class Search:
    def __eq__(self, other):
        raise AssertionError("unregister must use object identity")

    def __call__(self, key):
        events.append(("search", key))
        if key == "snakeeyes.test_codec":
            return info
        if key == "snakeeyes_malformed":
            return (info.encode, info.decode)
        if key == "snakeeyes_failure":
            raise RuntimeError("search raised")
        if key == "snakeeyes_pair":
            return (lambda x: (x,), lambda x: [x, 1], None, None)


search = Search()
name = b"++SnakeEyes.TEST --- CoDec!!"
assert register(search) == 0
assert encoder(name) is info.encode
assert events == [("search", "snakeeyes.test_codec")]
events.clear()
assert decoder(b"snakeeyes.test_codec") is info.decode
assert known(name) == 1
assert unregister(Search()) == 0
assert encoder(name) is info.encode
assert not events
assert encode(stream, name, None) is token
assert decode(stream, name, b"custom") is token
assert inc_encoder(name, None) is token
assert inc_decoder(name, b"custom") is token
assert reader(name, stream, b"custom") is token
assert writer(name, stream, None) is token
assert events == [
    ("encode", stream), ("decode", stream, "custom"),
    ("inc-enc",), ("inc-dec", "custom"),
    ("read", stream, "custom"), ("write", stream),
]
fails(UnicodeDecodeError, encode, stream, name, b"\xff")
assert known(b"snakeeyes-failure") == 0
fails(RuntimeError, encoder, b"snakeeyes-failure")
assert known(b"snakeeyes-malformed") == 0
fails(TypeError, decoder, b"snakeeyes-malformed")
fails(TypeError, encode, stream, b"snakeeyes-pair", None)
fails(TypeError, decode, stream, b"snakeeyes-pair", None)
fails(AttributeError, inc_encoder, b"snakeeyes-pair", None)

# A cache miss is not memoized. Removing just the first occurrence of a
# duplicate search function leaves one copy and invalidates positive hits.
assert register(search) == 0
events.clear()
assert known(b"snakeeyes_missing") == 0
assert known(b"snakeeyes_missing") == 0
assert events == [("search", "snakeeyes_missing")] * 4
events.clear()
assert unregister(search) == 0
assert encoder(name) is info.encode
assert events == [("search", "snakeeyes.test_codec")]
assert unregister(search) == 0
assert known(name) == 0
fails(LookupError, encoder, name)

# CPython snapshots the path length, then fetches each entry in the
# current path. Removing the first callback moves the second one.
def moving(key):
    if key == "snakeeyes_moving":
        assert unregister(moving) == 0


def moved(key):
    raise AssertionError("the second entry moved to an earlier index")


assert register(moving) == 0
assert register(moved) == 0
fails(IndexError, encoder, b"snakeeyes-moving")
assert unregister(moved) == 0

assert lookup_error(None) is codecs.lookup_error("strict")
fails(LookupError, lookup_error, b"snakeeyes-no-handler")
fails(TypeError, install, b"snakeeyes-handler", 42)
fails(UnicodeDecodeError, install, b"\xff", codecs.ignore_errors)
assert install(b"snakeeyes-handler", codecs.ignore_errors) is codecs.ignore_errors
assert lookup_error(b"snakeeyes-handler") is codecs.ignore_errors
fails(LookupError, lookup_error, b"snakeeyes_handler")


class ReplacingHandler:
    def __call__(self, exc):
        return ("", exc.end)

    def __del__(self):
        # The committed value is visible before cleanup of the old one.
        assert lookup_error(b"snakeeyes-reentrant") is codecs.ignore_errors
        codecs.register_error("snakeeyes-reentrant", codecs.replace_errors)


assert register_error(b"snakeeyes-reentrant", ReplacingHandler()) == 0
assert install(b"snakeeyes-reentrant", codecs.ignore_errors) is codecs.replace_errors
