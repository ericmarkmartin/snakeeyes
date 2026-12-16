# Bounded C string formatting

`PyOS_snprintf` and `PyOS_vsnprintf` share the one-string profile in
[StringFormat](sys-output.md#shared-format-profile). The input format and
argument are separate fractional loans. The output is an exclusive block
of exactly `capacity + 1` bytes, allowing the caller to frame any extra
storage. There is no null destination or zero-size query in this API.
The contract requires `0 < size < INT_MAX`, matching the assertions in
CPython 3.13.15 `Python/mysnprintf.c`.

A nonnegative return code gives the full required byte count before
the terminator. The stored string is the first `capacity` bytes, possibly
ending inside a UTF-8 sequence. A code at least as large as the supplied
size reports truncation. The `retry` lemma proves that if a second
permitted buffer holds that count plus one, a successful retry stores
the whole string with the same prefix. A negative return code leaves the
prefix unspecified. The platform relation can record libc effects such
as errno changes. Remaining bytes outside the visible string are opaque
except for the last byte, which the CPython wrapper always sets to NUL.

The Caesium proof of `client_terminated` calls the formatter with an
eight-byte block, ignores its status and then reads index seven. It proves
the read is legal and yields zero even on error, returning ownership
of the whole block. The `as_string` rule also lets the caller borrow the
visible string and recover the block for another use.

## Passing a va_list

On the pinned x86-64 Linux target, the native parameter adjusts from an
array of one 24-byte element to a pointer. The generator checks this shape
and the eight-byte alignment with the native compiler. Cerberus's
placeholder `int` would give the wrong parameter representation. For
these calls, the front end sees an opaque pointer. The source checker
restricts `va_list` to a trailing parameter. It accepts a single forward
to an approved API. For the two copying entries `PyUnicode_FromFormatV`
and `Py_VaBuildValue`, it also recognizes a
[checked retry](format-fields.md#cursor-lifetime-and-evidence) with the
same format and cursor after `PyErr_Clear`. The wrapper itself never
creates, traverses or ends a list.

`CAPI/VaList.v` gives each cursor exclusive storage plus a projection
relating the cursor to typed arguments and its backing storage. Active
lists carry the remaining argument types and values. A spent list can
only be ended, even if an implementation stopped early. Both states
keep pointee ownership separate. This API takes a list with one
`const char *` and returns it spent. APIs that use `va_copy` may instead
preserve the active resource when proved or specified to do so.

The projection, native argument setup and `va_end` are assumptions at this
boundary. The native adapter in `examples/os_print/inspect.c` creates and
ends a real list. Tests compare both clients on exact fits, truncation,
single-byte destinations, malformed UTF-8 and large precision. Guard
bytes detect writes outside the declared range.
