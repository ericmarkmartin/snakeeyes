# Unicode conversion, error handling and cached results

The [text contracts](../theories/Iris/Text.v) and
[codec contracts](../theories/Iris/Codecs.v) use logical code points,
byte sequences and an exception indicator. A caller may supply a known
string view while allowing the implementation to allocate or run
callbacks. The [C bindings](../theories/CAPI/Codecs.v) interpret input
storage and return an owned reference for each successful construction.
A sized input may contain NUL. The locale decoder still requires a
terminator when given a length.

## When the result is determined

For ordinary Unicode scalar values, UTF-8 encoding produces exactly
`flat_map utf8_char s`. A replacement handler is irrelevant on this
path. The [model](../theories/Runtime/Codecs.v) also describes successful
ASCII and Latin-1 conversions, and UTF-16 and UTF-32 encoding with the
little-endian target's byte order mark. The [incremental decoder
rules](stateful-decode.md) handle byte order on input. Custom codec
effects remain parameters of the runtime model.

A null errors pointer commonly selects the handler registered under
`strict`. A client needs evidence about that handler at the call's world
to conclude that malformed input must raise. In particular,
`run_invalid_utf8` requires both a proof that no Unicode string has the
given strict encoding and evidence that the current handler propagates
errors. The default ASCII and Latin-1 encoders raise directly on their
unrepresentable-character path.

## A cached replacement

The [string buffer test](../examples/string_buffers/check_string_buffers.py)
registers a temporary replacement handler, creates a string containing
`x` and U+D823, and calls `PyUnicode_AsUTF8AndSize`. On CPython 3.13.15 it
gets two bytes, `x?`. After restoring the old handler the same string
still compares equal to those bytes by `PyUnicode_EqualToUTF8` and
`PyUnicode_EqualToUTF8AndSize`. A newly constructed string with the
same code points and no cache fails both comparisons and raises on
encoding. The [text model](../theories/Runtime/Text.v) therefore tracks
cached bytes by world and object. For strings without surrogates a
cached representation agrees with the canonical encoding.

The relevant paths in the pinned interpreter are
`Python/codecs.c` (`PyCodec_RegisterError` and `PyCodec_LookupError`),
`Objects/unicodeobject.c` (`unicode_fill_utf8`, `unicode_encode_utf8`,
`unicode_decode_utf8` and `PyUnicode_EqualToUTF8AndSize`) and the UTF-8
encoder in `Objects/stringlib/codecs.h`. The default error branch of
that encoder calls `unicode_encode_call_errorhandler` even when the
internal policy enum is `_Py_ERROR_STRICT`. The error callback can
supply replacements or raise.

The [codec tests](../examples/codecs/check_codecs.py) reproduce this
behavior for the direct converters. The [Unicode error
tests](../examples/unicode_errors/check_unicode_errors.py) also show a
callback changing the handler between decoding the encoding and reason
arguments to `PyUnicodeDecodeError_Create`. CPython builds those arguments
in order with `"sy#nns"` in `Objects/exceptions.c`. Each test restores the
prior handler in a `finally` block.

## A client that encodes and decodes

[The C client](../examples/utf8_roundtrip/utf8_roundtrip.c) encodes a
string, passes the temporary bytes object to
`PyUnicode_FromEncodedObject` with null encoding and errors, then releases
the temporary. Its [parser proof](../theories/Runtime/UTF8Roundtrip.v)
establishes that the existing UTF-8 decoder consumes the entire encoding
of every valid scalar sequence and returns those same code points. It
covers embedded zeros, non-BMP characters and all four encoding widths.

The [Iris proof](../theories/Iris/UTF8Roundtrip.v) uses the shared
temporary-reference protocol. Failure of the first call bypasses both
subsequent calls. The second call can raise and must still be followed by
a release with that exception pending. The [generated client
proof](../examples/utf8_roundtrip/Proof.v) recovers the original text on
success under `utf8_exact` and the assumption that releasing the bytes
preserves the new string's view. For an uncached surrogate under strict
handling, the client propagates the encoder's exception directly.
The [native regression](../examples/utf8_roundtrip/check_utf8_roundtrip.py)
also forces the second call to fail by supplying invalid replacement
bytes, and checks the identity of the exception across cleanup.
