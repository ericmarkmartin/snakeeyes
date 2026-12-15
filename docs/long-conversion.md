# Parsing integers and converting pointers

`Runtime/LongLiteral.v` implements the byte grammar used by
`PyLong_FromString` in CPython 3.13.15. The parser accepts a sign, base
prefixes, digit separators and surrounding ASCII whitespace. It keeps
the spelling of the digits, including underscores, for possible use by
`_pylong.int_from_string`. Automatic-base numbers with leading zeroes
are rejected only after conversion if the magnitude is nonzero.

`Runtime/LongConversion.v` separates syntax, the interpreter's digit
limit, conversion and publication. `PyLong_GetInfo` describes the build,
including its default limit and threshold. The current interpreter limit
can change independently. Power-of-two bases bypass it. Successful ordinary
conversions yield the specified integer. For decimal inputs over 6,000
digits on builds with the Python helper, the same numeric conclusion
requires a trusted helper. An arbitrary replacement may return a different
integer or raise. The native regression test demonstrates both the
replacement result and rejection of a non-integer.

The Caesium contract preserves the input string share. A supplied end
slot receives a pointer into that same string on syntax errors and on
success. Invalid bases, digit-limit failures and computation failures
leave its old bytes intact. The model also allows an error applying the
sign after the digits have been consumed. The exception constructor is
a parameter since even reporting a syntax error can fail, for example
while decoding the diagnostic text. The decimal client omits the slot
and proves the numeric result on success for at most 6,000 digits.

`PyLong_FromVoidPtr` creates an unsigned address integer. On LP64,
`PyLong_AsVoidPtr` accepts signed negatives through −2⁶³ and nonnegative
integers below 2⁶⁴. It does not invoke `__index__`. The numeric contract
describes the low 64 bits, and the pending exception distinguishes a
successful null pointer from failure.

Recovering an original Caesium pointer additionally requires a binding
law about pointer provenance. `recover_api` makes that assumption explicit
with a conversion witness and a live allocation fragment, or a null
pointer. It covers interior and one-past pointers. In
`examples/long_conversion`, `wp_live_roundtrip` preserves the caller's
read share while converting to an integer, recovering the pointer and
releasing the intermediate reference. Failure to create the integer
returns null with a pending exception and the same read share. Integer
arithmetic by itself grants no access to memory.
