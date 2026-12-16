# Formatting Python strings and bytes

[Typed Unicode fields](format-fields.md) support mixed arguments,
callbacks and a second call on a preserved cursor. This page describes
what `PyUnicode_FromFormat`, `PyBytes_FromFormat` and their `V` variants
share in the [one-string format profile](sys-output.md#shared-format-profile).
The checked variadic calls pass one `const char *`. All four constructor
contracts return both input loans and either a new reference with known
contents or NULL with an exception pending.

For a nonnegative precision, the Unicode path first limits bytes and
then decodes UTF-8 with replacement. The bytes path copies raw data and
uses the full input when the precision is zero. For example,
`"%.0s"` applied to `"A"` produces `""` and `b"A"`, respectively. This is
the `prec <= 0` branch in CPython 3.13.15
`Objects/bytesobject.c:328–346`. Positive precision can split a UTF-8
sequence, leaving raw partial bytes in one result and U+FFFD in the
other.

The [cursor protocol](os-print.md#passing-a-va_list) reflects the pinned
implementations. `PyUnicode_FromFormatV` in
`Objects/unicodeobject.c:3082–3136` uses `va_copy` and traverses the copy,
preserving the incoming cursor on both exits. `PyBytes_FromFormatV`
uses the incoming cursor directly. Its postcondition gives the caller
a spent list to end. A real variadic adapter exercises both paths and
calls the Unicode wrapper twice with the same cursor.

The generated `client_check` discards the constructor result using
`Py_DecRef` and takes any exception with `PyErr_GetRaisedException`.
The Iris rule `run_check` also works for other object-returning effects.
It accounts for finalizer effects after success and the no-op NULL
release after failure. The client returns an owned exception or NULL,
with a clear indicator either way.

`examples/formatted_objects/probe.c` is a full-header CPython test in
a separate process. It fails one object allocation during formatting,
then checks that `client_check` returns a `MemoryError` instance and leaves
the indicator clear. The generated client itself only uses the Limited API.
