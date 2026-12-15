# Formatted exceptions and warnings

These contracts use the same [one-string format profile](sys-output.md#shared-format-profile)
as the Unicode formatter. An ASCII format with escaped percent signs and
one `%s` or `%.Ns` conversion accepts a NUL-terminated narrow argument.
Precision limits bytes before decoding with replacement. All inputs retain
their respective shares or reference permissions on both exits.

## Replacing a pending exception

`PyErr_Format` and `PyErr_FormatV` always return NULL. They first clear any
pending exception. In CPython 3.13.15 `Python/errors.c` this happens in
`_PyErr_FormatV` before `PyUnicode_FromFormatV`. The model distinguishes
the old indicator from the exception currently being handled. Releasing
the old exception may execute code. Formatting starts in the resulting
world. The Unicode path uses a copy of the incoming list, so the active
`va_list` resource is returned.

A formatting failure itself becomes the new pending error. Otherwise
`_PyErr_SetObject` normalizes the requested exception and chains it with
the handled exception. Model parameters include constructor calls and
failure diagnostics, including the possibility of a failing `repr` on a
non-exception class. The temporary string is dropped with the resulting
error pending. The proof of `client_capture` takes that exception as an
owned reference and leaves a clear indicator.

Native checks observe destruction of an old exception before the new
constructor runs, implicit chaining inside an exception handler, a
constructor that raises and a failing `repr` while reporting an invalid
class.

## Warnings and resource sources

The warning contracts start with a clear indicator and a positive stack
level. `PyErr_WarnFormat` defaults a null category to `RuntimeWarning`.
`PyErr_ResourceWarning` fixes the category to `ResourceWarning` and
accepts an optional source. CPython 3.13.15 `Python/_warnings.c` converts
Python `None` to a missing source before display. A real source is passed
to the display callback. It does not change filter selection or the keys
used to suppress repeats.

Both operations construct Unicode messages, then reuse the frame lookup,
registry, category constructor and [warning filter policy](warnings.md).
Suppression and successful display return zero. Failure or promotion to
an error returns minus one and leaves the exception pending. The
`client_warning_error` proof takes the indicator on both exits. It
accounts for default warning delivery, promotion, formatting failure
and errors raised by display hooks.
