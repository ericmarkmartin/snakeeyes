# Decoding byte escapes

The executable parser in `Runtime/ByteEscape.v` follows the counted input
in CPython 3.13.15 `Objects/bytesobject.c`. Embedded zeroes are data.
A bad hex escape consults the error policy and can skip one hex digit.
An unrecognised policy therefore succeeds on well-formed input. A trailing
backslash always fails.

The parser defers the first unknown escape or oversized octal warning until
syntax checks and byte construction succeed. The runtime relation separates
scratch allocation failure, syntax errors and warning callbacks. A promoted
warning consumes the temporary result through the model's release effect.
The reason codes abstract from exception messages and warning locations.

`Iris/ByteEscape.v` derives a successful bytes view from a concrete parse.
`CAPI/ByteEscape.v` supplies the pointer and length, the optional error name
with read permission, and the two unused compatibility arguments.
`examples/byte_escape` proves both the general entry point and a strict
client that passes NULL for the error mode. Its native checks cover the
warning order and promotion, malformed hex, octal overflow and binary input.
