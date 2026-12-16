# Setting an exception from a C string

`DiagnosticCounts.wp_diagnostic_clients` verifies the generated C clients
`client_set_string` and `client_bad_internal` against `set_string_spec`
and `builtin_spec`. Both link to the same CPython thread lookup and internal
string setter. The initial indicator is clear. The result is a pending
exception, including when decoding the message itself fails.

## Paths through CPython

* `DiagnosticServices.wp_PyErr_SetString` follows the forwarded class and
  string through the public entry point. `DiagnosticString.wp__PyErr_SetString`
  executes the UTF-8 conversion call and branches on its actual result.
  A null result propagates the decoder's error. A live result becomes the
  argument of `_PyErr_SetObject`, then the temporary reference is dropped
  with the new exception pending. The input string and class handle are
  restored on either path.
* `DiagnosticBuiltin.wp_PyErr_BadInternalCall` covers the exported nullary
  function. It reads `PyExc_SystemError` and calls the internal string setter
  on `"bad argument to internal function"`. The class handle, readable
  global, literal and class validity are part of `bad_internal_state`, so
  the proof uses only one copy of each.
* CPython's internal macro passes the filename and line to
  `_PyErr_BadInternalCall`. `DiagnosticCall.wp__PyErr_BadInternalCall`
  proves this separate path through the thread lookup and global load to
  the formatting call. The required formatting service receives the actual
  thread, exception, format, filename and signed line number.

## Assumptions and extraction

`MessageTest` and `MessageCounts` share the non-null test and release
proofs with the formatted-error path. The counted theorem derives pointer
testability from a live root. It executes the extracted `Py_DECREF` with
the checked immortal-bit specialization described in
[reference counts](reference-counts.md). Destruction on the last reference
still needs a deallocator contract. Its effects must satisfy the message
release relation, including preservation of the pending exception.

The UTF-8 conversion and `_PyErr_SetObject` calls use service contracts.
A successful conversion must preserve validity of the chosen exception
class. For the nullary function, `bad_internal_model` relates the fixed
message to the abstract built-in error and preserves the class's validity
for later calls. This condition covers failures while producing the message
as well as successful installations.

The `diagnostic` mode of `scripts/generate-cpython-runtime` extracts the
four entry points from the pinned `Python/errors.c` and the inline thread
lookup. It checks prototypes and the TLS declaration against both the
preprocessed source and the extracted unit. It removes one disabled
assertion, names the two checked string literals and specializes the sole
`_PyErr_Format` call to its fixed five-argument shape. The generator checks
native object code for the adapter on the pinned target. The initial
file-and-line rule takes this adapter as a service.

## Reporting an invalid argument

The `badargument` mode extracts `PyErr_BadArgument` from
`Python/errors.c`. It checks both sets of declarations and names the
literal `bad argument type for built-in operation`. The generated body
receives the same thread accessor and internal setter used by the other
diagnostics. [DiagnosticCall](../implementations/cpython/DiagnosticCall.v)
shares their thread lookup and global class load. Each proof checks the
statement of the generated body, including its own return operand.

[BadArgument](../implementations/cpython/BadArgument.v) verifies the
generated `client_bad_argument` against `builtin_spec`. The return value
is zero and the indicator carries the newly pending exception. The
literal loan must supply a valid class from `PyExc_TypeError` and be
restorable in the world reached after any callbacks. A model premise
relates the setter's result to `BadArgument`, including the case where
message creation raises a different exception.

[BadArgumentCounts](../implementations/cpython/BadArgumentCounts.v)
also proves a single call directly against the fixed message. It
executes `PyUnicode_FromString` on a bounded literal and supplies its
decoder from the [ASCII path](cpython-unicode.md#the-native-ascii-prefix-loops).
It derives pointer testability from a live root, gets the current
thread from its counted runtime and executes the temporary message's
`Py_DECREF`. The scan and allocation resources for this message,
`strlen`, object installation and final deallocation remain parameters.

## Formatting the internal diagnostic

[DiagnosticFormat.v](../implementations/cpython/DiagnosticFormat.v)
derives that service from a fixed call to the extracted
`_PyErr_FormatV` worker. The external
[cursor scope](../implementations/cpython/CursorScope.v) supplies a
`VaList.active` cursor to the worker and recovers it afterward. This
premise covers the wrapper's variadic entry and exit, including
`va_start` and `va_end`. It says nothing about exceptions, rendering or
the contents of arguments. General C variadic calling conventions remain
outside the proof.

[DiagnosticFormatArgs.v](../implementations/cpython/DiagnosticFormatArgs.v)
proves that `"%s:%d: bad argument to internal function"` parses into
the selected fields and requests a narrow string pointer followed by
a signed `int`. The call separately borrows the format string, the
filename bytes and the live exception class. If rendering succeeds,
the Unicode formatting semantics determines the message contents.
The proof tracks the decoded filename temporary through its release and
combines it with the signed line number and literal suffix.

[TupleFormat.v](../implementations/cpython/TupleFormat.v) applies
this result to negative allocation and rejected self-assignment.
The sequence runtime owns the diagnostic data throughout both clients.
The non-ABI services are clearing the indicator, rendering via
`PyUnicode_FromFormatV`, installing the exception with
`_PyErr_SetObject` and possibly destroying the message on its last
reference. The proof runs the actual temporary `Py_DECREF`.
`list_format_reset` also lifts a reserve-only `_PyErr_Clear` service
when the model permits that operation to leave the sequence graph
unchanged.
