# Exception field clients

The [field contracts](../theories/CAPI/ExceptionFields.v) use the same
exception identities as pending and handled exceptions. The caller supplies
evidence that an object is an initialized exception instance or, for
`PyExceptionClass_Name`, an exception class. Field access reads the stored
values directly, bypassing Python property overrides.

| C operation | Ownership and result |
| --- | --- |
| `PyException_GetArgs` | Returns a strong reference to the stored arguments. |
| `PyException_GetCause`, `PyException_GetContext`, `PyException_GetTraceback` | Return a strong reference when present. An absent field gives C `NULL` and preserves the pending indicator. |
| `PyException_SetCause`, `PyException_SetContext` | Consume the supplied reference. Passing C `NULL` clears the field. Setting the cause also suppresses implicit context display. |
| `PyException_SetArgs`, `PyException_SetTraceback` | Retain a supplied object without consuming the caller's reference. Pass Python `None` to clear a traceback. Passing C `NULL` requests deletion and fails. |
| `PyExceptionClass_Name` | Lends fractional read access to the terminated type name. Returning the loan recovers the runtime resource for further calls. |

[The generic Iris protocol](../theories/Iris/ExceptionFields.v) separates
a borrowed argument from an optional reference consumed by a setter.
Its transfer lemma works for either link as source or destination.
The Caesium binding also proves the original traceback status contract
equivalent to the logical effect.

The [context-to-cause client](../examples/fields/fields.c) transfers the
getter result directly into the setter. An old cause can run a finalizer
when dropped, and that finalizer can change the cause again. The
[proof](../examples/fields/Proof.v) establishes the precise field value on
return when the old cause was absent. In the general case
[the store rule](../theories/Runtime/ExceptionFields.v) describes the value
visible just before releasing the old reference.

## Unicode exceptions

The [Unicode error rules](../theories/Runtime/UnicodeErrors.v) cover all
24 public decode, encode and translate error functions on the target.
The `object` field is a byte sequence for decoding and Unicode text for
encoding or translation. Deleting a field or assigning an object with the
wrong type can make subsequent getters fail.

[The Unicode error contracts](../theories/Iris/UnicodeErrors.v) use a
single output-cell protocol for position reads. The generic invalid-input
and set-then-get lemmas are applied to the existing C status contract
through an equivalence with the shared `Py_ssize_t` cell.

The position setters store signed `Py_ssize_t` values verbatim. The getters
clip positions independently to the current input. For an input of positive
length *n*, start lies in [0, *n* − 1] and end lies in [1, *n*]. On empty
input, start is −1 and end is 0. Both cases return status 0. If checking
the input object fails, status is −1 and the output slot keeps its previous
contents. The [round-trip proofs](../examples/unicode_errors/Proof.v) and
[native tests](../examples/unicode_errors/check_unicode_errors.py) cover
these distinctions.

`PyUnicodeDecodeError_Create` takes terminated UTF-8 encoding and reason
strings and a separately sized byte buffer, including any embedded NULs.
The constructor rule links all five original arguments to the initialized
fields. Later position updates preserve the original argument tuple.
`SetReason` decodes the new UTF-8 reason before replacing the old field
and allows re-entry when dropping the old value. A [codec error
handler](codecs.md) may supply replacements for malformed input and
change the policy used for a later argument.
