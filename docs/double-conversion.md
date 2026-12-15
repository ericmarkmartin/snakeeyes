# Converting between text and opaque doubles

This profile follows CPython 3.13.15 with the short-float backend.
`Runtime/DoubleText.v` implements scanning and rendering. The conversion
model in `Runtime/DoubleConversion.v` shares the opaque double type and
error sentinel of [Floating](../theories/Runtime/Floating.v). It supplies
decimal rounding, digit generation and classification. The proofs use
identity of carried values without requiring C floating-point operations
or a model of IEEE arithmetic.

## The shared floating-point protocol

[The generic Iris contracts](../theories/Iris/Floating.v) handle
extraction, bounds, constructors, conversion from strings and float
metadata. They use the same opaque payload type as the text conversions.
A known float or complex payload determines an exact result with no
callback. Otherwise the extraction relation can invoke Python. The
[Caesium binding](../theories/CAPI/Floating.v) proves equivalences for
the six existing contract families, including the ambiguous error
sentinel and new-reference ownership. The floating-point clients use
the generic composition lemmas to pass limits straight into constructors.
The formatting clients use the known-payload lemma.

## Reading

The scanner follows `Python/dtoa.c`'s `_Py_dg_strtod` and the special
value fallback in `Python/pystrtod.c`. It handles a sign, decimal point,
optional complete exponent and case-insensitive infinity and NaN forms.
Leading space fails. An underscore ends a numeric prefix and an
incomplete exponent is entirely unconsumed. The bounds on fractional
and significant digits match the pinned backend.

`PyOS_string_to_double` first checks for a backend allocation failure,
then checks the input and finally applies any caller-supplied overflow
exception. A null end pointer requests the entire C string. A supplied
slot gets the exact cursor even on overflow, and points back to the
first byte on a missing prefix or allocation failure. A literal infinity
bypasses the decimal overflow test. The model conservatively permits a
backend allocation failure on a decimal token. The caller needs a valid
exception class when requesting an overflow error. Raising it may
execute Python. Both conversions take and return the thread's error
number resource without promising a particular final `errno`.

`client_parse` returns the opaque double directly. The indicator
distinguishes a successful `-1.0` from the same value used on error.
`client_delimiter` proves the offset lies inside the original terminated
buffer and reads the next byte even on failure. It reconstructs the
original read share and preserves the post-call exception.

## Writing

`PyOS_double_to_string` accepts an ASCII format code in this binding,
a precision from zero through one million and the four low flag bits.
The precision bound keeps the backend's signed integer calculations
away from overflow. The model normalizes the seven supported codes,
checks repr precision, and accounts for the special zero precision of
general formatting. Invalid codes and a nonzero repr precision produce
an error before any classifier write. The finite renderer pads and
places decimal digits, selects an exponent, handles alternate form,
and applies sign, decimal point and negative-zero flags. The special
renderer ignores a NaN's sign but honors a requested plus sign.

The classifier on a successful call has the documented value 0, 1 or
2. On a finite conversion the implementation stores 0 before allocating
the output. Failure of that allocation may therefore leave 0 in the slot.
Other failures in this profile preserve its original bytes. This
ordering follows `format_float_short` in `Python/pystrtod.c`.

`client_format` and `client_classify` require a known float payload.
Under that premise `PyFloat_AsDouble` extracts the value without a
fallible callback. The generated clients pass it directly as an
argument. Their proofs avoid declaring a C double parameter or local.
A successful output contains a C string, the unused suffix of the
actual allocation and the matching [PyMem ticket](memory.md).
`client_classify` composes the formatter with `PyMem_Free` on both
exits, including a null result. Its decimal character constant 114 is
checked against `'r'` in the native adapter.

The native regression suite includes invalid input, end-pointer reads,
custom overflow exception constructors, all seven format codes, signed
special values, optional classifier storage and 300 deterministic
binary64 samples for finite repr round trips.
