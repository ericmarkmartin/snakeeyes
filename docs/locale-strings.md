# Locale strings and surrogateescape

`Py_DecodeLocale` and `Py_EncodeLocale` use an explicitly preinitialized
configuration. The Iris specification requires that resource and returns
it after each operation. The configured host-locale conversion relation is
a parameter. UTF-8 mode has an executable model and a roundtrip theorem on
the Linux ABI with a signed 32-bit `wchar_t`.

`Runtime/SurrogateEscape.v` uses `StatefulDecode.read8` to decode a
well-formed scalar. At an invalid or incomplete sequence it escapes the
first byte to U+DC80 through U+DCFF, then resumes at the following byte.
The proof checks the arithmetic of one- through four-byte encodings and
proves that every NUL-free byte string decodes to valid, encodable input.
Encoding that input with `PathConversion.fs_char` recovers the original
bytes. Encoding an unrelated wide string can fail at its first unsupported
surrogate.

`Runtime/LocaleStrings.v` distinguishes allocation failure from invalid
input. Both return NULL without raising a Python exception. Decoding writes
the character count on success, `SIZE_MAX` after allocation failure and
`SIZE_MAX - 1` after a conversion error. Encoding writes the error index
for an invalid character and `SIZE_MAX` otherwise. Both output slots are
optional. The input excludes embedded terminators and requires valid
Unicode code points for wide input.

The Caesium binding tracks the entire allocation, including the decoder's
unused tail beyond the terminating word. `wp_roundtrip` verifies a client
that borrows the wide prefix for encoding, rejoins the raw block and frees
it with `PyMem_RawFree` even if encoding failed. Its successful result is
a separately owned copy in the Python memory domain. `wp_discard` verifies
a second client that obtains the copy and releases it via `PyMem_Free`.
Both proofs consume the allocation-domain rules in `CAPI/Memory.v`.

The native tests run in UTF-8 mode. They compare the terminated results
against Python's surrogateescape codec, exercise malformed sequences and
check optional lengths, error positions and both release paths.
