# Formatted exceptions and warnings

The [typed clients](../examples/format_alerts/format_alerts.c) combine
[Unicode fields](format-fields.md) in `PyErr_Format`, `PyErr_FormatV`,
`PyErr_WarnFormat` and `PyErr_ResourceWarning`. For example, `%R:%S at %zd`
can run two Python methods on the same receiver before printing a signed
index. Each call recovers its format bytes, argument loans and any active
input cursor, including on a rendering error.

The [one-string clients](../examples/formatted_errors/Proof.v) use
[the simpler profile](sys-output.md#shared-format-profile). Their
precision limits bytes before decoding with replacement. Both profiles
share [the relations for installing exceptions and delivering warnings](../theories/Runtime/FormattedErrors.v).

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
class. The [typed tests](../examples/format_alerts/check_format_alerts.py)
also pass a single `va_list` twice. The first `__repr__` changes the receiver
and raises. After the caller takes that exception, the second call observes
the mutation, drops the temporary representation before invoking `__str__`
and prints the minimum signed index.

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

A rendering callback can change the filter before it is consulted. In
the native test, a previously ignored warning becomes an exception
because `__repr__` selects the error action. A failure of `__repr__`
itself skips the filter entirely.

## What the proofs require

[MessageProduction](../theories/Iris/MessageProduction.v) starts from a
constructor that returns an owned handle or an error. It keeps the message
root local to its consumer. [MessageError](../theories/Iris/MessageError.v)
first clears the indicator, then renders. It checks the exception class
in the resulting world. The setter and the release operation both get
the exact handle that passed the non-null test, and the release observes
the resulting pending exception. [MessageWarning](../theories/Iris/MessageWarning.v) releases the
message after delivery with the indicator left by that operation.

[MessageLink](../theories/CAPI/MessageLink.v) specializes both protocols
to Caesium. It requires the Unicode constructor contract, individual
services for the remaining operations, and a proof that the entry follows
that sequence of calls with the right return convention. For [CPython's cursor entry](cpython.md#formatting-a-pending-exception),
the proof checks the translated body, thread lookup, clearing and
reference-count operations. Rendering, setting the exception and
last-reference deallocation still have service contracts.

In the [callback proof](../examples/format_alerts/Callback.v), the
first representation enters the method and aborts the writer with a
lookup exception. `client_capture` returns a new reference to that
exception and clears the indicator. The warning wrapper returns −1
and leaves the same exception pending. Neither exit depends on what
the requested exception class or warning filter would have done.
