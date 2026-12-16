# Writing formatted messages to sys streams

The [single-string clients](../examples/sys_output/sys_output.c) pass
a dynamic format and one `const char *` to
`PySys_WriteStdout`, `PySys_WriteStderr`, `PySys_FormatStdout` or
`PySys_FormatStderr`. Both input strings are NUL-terminated, fractionally
owned and returned to the client. The checked variadic projection fixes
the argument type. The Iris precondition separately requires the format to
parse with the intended argument count and conversion. The two Unicode
output functions also have [typed field contracts](#typed-unicode-fields).

## Shared format profile

`Runtime/StringFormat.v` accepts ASCII literals, escaped `%%` and exactly
one `%s` or `%.Ns` with decimal precision at most 2147483647. The precision
counts bytes before decoding, even when it splits a UTF-8 sequence.
The parser rejects other conversions, embedded NULs, missing or extra
conversions, and oversized precision. The C string and Unicode renderers
share this parser. The Unicode renderer uses the complete UTF-8 decoder's
replacement policy, including the distinction between incomplete valid
prefixes and prefixes that would encode surrogates. This follows
`Objects/unicodeobject.c` in CPython 3.13.15, particularly
`unicode_fromformat_write_cstr`.

After building the theories, run
`nix develop -c python3 examples/sys_output/crosscheck.py` for 1,298
paired comparisons against the C library path through `PyOS_snprintf`
and the Unicode path through `PySys_FormatStdout`.

## Output and fallback

The runtime follows `Python/sysmodule.c` lines 4102–4250 in CPython
3.13.15. Both paths detach the caller's pending exception, acquire a
strong stream reference when available and restore the original exception
at the end. Method lookup, calls, cleanup and stream lookup can change the
world. The return value of the stream's `write` method is decref'd without
interpreting it as a length. The model records attempts to use the C
stream via `fputs`. It makes no delivery or flushing guarantee.

* `Write` formats at most 1,000 bytes. A nonnegative return code records
  the full required length. For a negative libc status the content before
  the first NUL is unspecified. Either failure or a result over 1,000
  bytes triggers a separate `... truncated` write. The initial write
  decodes the bounded prefix strictly. If decoding or writing fails, the
  error is cleared and the raw bytes go to the C stream. The marker uses
  the original file, even if the first callback redirected the stream.
  A marker failure is still pending during its own C fallback and file
  cleanup. Clients can use bounded precision to avoid truncation.
* `Format` builds the full Unicode message before looking up the stream.
  If formatting fails the operation skips stream lookup and delivery.
  Otherwise a failed Python write falls back to the UTF-8 encoding of
  the resulting message, provided that obtaining the UTF-8 cache succeeds.

In both cases a missing stream takes the fallback path. The model
distinguishes lookup errors, exceptions cleared immediately and temporary
errors released after restoring the caller's exception. The libc and
Python effects are parameters of the model.

The `client_mirror` proof composes the two styles with the same string
loans and exception. It looks up stderr in the world left by the stdout
operation. Native tests include reentrant redirection, independent marker
failures, invalid UTF-8, missing streams and the saved exception's identity.

## Typed Unicode fields

The [typed wrappers](../examples/format_stream/format_stream.c) pass
objects and a signed index to `PySys_FormatStdout` and
`PySys_FormatStderr`. They use the [Unicode writer](format-fields.md)
with the same callbacks, dynamic bounds and loan requirements. A method
can redirect output before the runtime looks up the stream. It can also
raise and prevent that lookup altogether.

The [saved indicator rule](../theories/Iris/SavedIndicator.v) uses the
same take and replace contracts as the exception API. It keeps the
original exception alive outside the indicator while the body executes.
If rendering fails, the caller's pending error is restored before the
temporary formatting exception can be finalized. The old one-string
output relation has the [same save and restore behavior](../theories/Runtime/FormatStream.v).

| Existing state or event | Next operation |
| --- | --- |
| Rendering raised | Restore the original indicator and discard the rendering exception |
| Stream lookup raised | Clear that error, then request UTF-8 for the message |
| Python `write` succeeded | Release its result and then the stream |
| Python `write` raised | Clear that error and try UTF-8 while keeping the stream alive |
| UTF-8 acquisition raised | Skip `fputs` and release the acquired objects with the error pending |

[StreamRoute](../theories/Iris/StreamRoute.v) proves the lookup and
fallback order. [StreamWrite](../theories/Iris/StreamWrite.v) accounts
for the owned result of `write` and borrows the UTF-8 buffer through the
C write. A Python file sees the entire Unicode object, including embedded
zeros. For `"é\0🐍"`, the C fallback passes only the two bytes of `é` to
the output relation. An uncached lone surrogate under strict conversion
cannot reach the C write.

[The binding proof](../theories/CAPI/StreamLink.v) connects the
protocol to a Unicode constructor and stream services. The generic
binding assumes a correspondence between the entry and that sequence
of calls. [The CPython proof](cpython-streams.md#from-the-cursor-to-the-shared-contract)
checks this sequence for the translated `sys_format` worker, starting
with a live argument cursor. [The client proofs](../examples/format_stream/Proof.v) use
the resulting contract. In the [callback example](../examples/format_stream/Callback.v)
the same `__repr__` raises the same lookup exception as in the
[formatted error example](formatted-errors.md). Here taking the indicator
returns the original saved exception instead. The postcondition exposes
the heap after discarding the lookup exception.

The [native tests](../examples/format_stream/check_format_stream.py)
exercise redirection during rendering, repeated operands, a failing
stream, a missing stream, zero bytes, surrogates, the lifetime of a
temporary result and preservation of the handled and pending errors.
