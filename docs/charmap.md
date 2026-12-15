# Character maps and encoded objects

[The runtime rules](../theories/Runtime/CharMap.v) describe nine Unicode
entry points. The [generic Iris layer](../theories/Iris/CharMap.v)
separates object handles, byte buffers, encoding names and error-policy
arguments. The [Caesium binding](../theories/CAPI/CharMap.v) accepts
fractional read access to an encoding name, so a caller can use the
static result of `PyUnicode_GetDefaultEncoding` directly. A
[composed client](../examples/charmap/Proof.v) proves that this produces
the expected text for well-formed UTF-8 bytes.

## Character maps

`PyUnicode_BuildEncodingMap` inverts the first 256 positions of a nonempty
string, using the last index of each duplicate. CPython's compact table
reserves byte zero for U+0000. The model also accounts for the limit on
distinct blocks, non-BMP characters and the U+FFFE sentinel. The dictionary
fallback retains U+FFFE as an ordinary key. The compact map omits it.

For `PyUnicode_DecodeCharmap`, a C `NULL` mapping selects Latin-1.
A missing entry, Python `None`, the integer 65534 or the one-character
string U+FFFE requests error handling. A longer string can contain U+FFFE
as ordinary output. Encoding accepts integers in the byte range or byte
strings. `PyUnicode_AsCharmapString` rejects a C `NULL` mapping.

For a stable table, the rules compute the output. Exact Unicode decoding
tables use their stored code points. A dynamic mapping or custom error
handler may invoke Python code. The model keeps those effects explicit
and stops predicting text once an unknown handler takes control.

## Registry and buffer adapters

`PyUnicode_FromEncodedObject` handles byte strings directly, rejects
Unicode input, and borrows a buffer from other exporters. The empty-buffer
case releases the export before optional name validation. A nonempty
export lasts through decoding, including errors.

The four deprecated `PyUnicode_AsEncoded*` and `PyUnicode_AsDecoded*`
object and Unicode adapters covered here can raise a deprecation warning
before [registry dispatch](codec-registry.md). The Unicode variants
validate the codec result. CPython's decode-to-Unicode variant can also
replace a short string subclass instance by a canonical string.
[Native tests](../examples/charmap/check_charmap.py) exercise warnings
as errors, result identity, export release and mapping callbacks.
