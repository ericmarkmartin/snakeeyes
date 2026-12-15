"""Exercise the six Limited API codec error handlers."""
import ctypes as c
import sys

lib = c.PyDLL(sys.argv[1])


def bind(name, *extra):
    fn = getattr(lib, "client_" + name)
    fn.argtypes = [c.py_object, *extra]
    fn.restype = c.py_object
    return fn


def rejected(fn, value):
    try:
        fn(value)
    except TypeError:
        return
    raise AssertionError((fn, value))


strict = bind("strict")
ignore = bind("ignore")
replace = bind("replace")
xml = bind("xml")
backslash = bind("backslash")
name = bind("name")
ignore_through = bind("ignore_through", c.c_ssize_t)

cause = ValueError("existing instance")
try:
    strict(cause)
except ValueError as raised:
    assert raised is cause
else:
    raise AssertionError("strict returned normally")
rejected(strict, 0)

decode = UnicodeDecodeError("utf-8", b"\0\x80\xffA", 0, 3, "bad encoding")
encode = UnicodeEncodeError("ascii", "!Aé\u2603🐍\ud800@", 1, 6, "non-ASCII")
translate = UnicodeTranslateError("xAé🐍y", 1, 4, "undefined")
for fn in (ignore, replace, xml, backslash, name):
    rejected(fn, cause)
    rejected(fn, 0)
for fn in (xml, name):
    rejected(fn, decode)
    rejected(fn, translate)

assert ignore(decode) == ("", 3)
assert ignore(encode) == ("", 6)
assert ignore(translate) == ("", 4)
assert replace(decode) == ("\ufffd", 3)
assert replace(encode) == ("?????", 6)
assert replace(translate) == ("\ufffd" * 3, 4)
assert xml(encode) == ("&#65;&#233;&#9731;&#128013;&#55296;", 6)
assert backslash(decode) == (r"\x00\x80\xff", 3)
assert backslash(encode) == (r"\x41\xe9\u2603\U0001f40d\ud800", 6)
assert backslash(translate) == (r"\x41\xe9\U0001f40d", 4)
assert name(encode) == (
    r"\N{LATIN CAPITAL LETTER A}\N{LATIN SMALL LETTER E WITH ACUTE}"
    r"\N{SNOWMAN}\N{SNAKE}\ud800", 6,
)

for raw in (-sys.maxsize - 1, -1, 0, 1, 2, sys.maxsize):
    for data in (b"", b"a", b"abcd"):
        err = UnicodeDecodeError("utf-8", data, 0, 1, "failure")
        assert ignore_through(err, raw) == ("", min(len(data), max(1, raw)))
        assert err.end == raw

# Missing or wrong-typed input makes the position getter fail.
decode.object = "not bytes"
for fn in (ignore, replace, backslash):
    rejected(fn, decode)
del encode.object
for fn in (ignore, replace, xml, backslash, name):
    rejected(fn, encode)
