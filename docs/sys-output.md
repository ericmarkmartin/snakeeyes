# Writing formatted messages to sys streams

The clients pass a dynamic format and one `const char *` to
`PySys_WriteStdout`, `PySys_WriteStderr`, `PySys_FormatStdout` or
`PySys_FormatStderr`. Both input strings are NUL-terminated, fractionally
owned and returned to the client. The checked variadic projection fixes
the argument type. The Iris precondition separately requires the format to
parse with the intended argument count and conversion.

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
