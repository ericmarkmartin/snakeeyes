# CPython Unicode substrings

The `unicodeslice` mode of `scripts/generate-cpython-runtime` extracts
`PyUnicode_Substring`, `unicode_result_unchanged`,
`_PyUnicode_FromASCII` and `PyUnicode_FromKindAndData` from the pinned
`Objects/unicodeobject.c`. It checks parameter types, layouts, width
constants, diagnostics and the single `PyUnicode_KIND` read.
The generated file includes the preprocessed C. The translation
calls the same state-byte accessor as the other Unicode proofs.
The generator compares native code before and after inlining that
accessor. Disabled assertions and the three diagnostic literals are
handled by the shared extraction checks.

## Dispatch and arithmetic

`UnicodeSubstring.wp_PyUnicode_Substring` accepts arbitrary signed
start and end values that fit the target's `Py_ssize_t`. It proves
the extracted CPython control flow using `UnicodeSliceBranches.ul_route`.

1. Read the string length and clip the upper bound to that length.
2. If the range is the entire string, call `unicode_result_unchanged`.
   This includes an empty string sliced from zero to zero.
3. If either bound is negative, call `PyErr_SetString` for
   `IndexError` and return null.
4. A start at or beyond the string's end, or a reversed interval,
   goes directly to `unicode_get_empty`.
5. Otherwise subtract the bounds and read the encoding. An ASCII
   source passes a byte pointer to `_PyUnicode_FromASCII`.
   Other sources use `PyUnicode_FromKindAndData` with a signed byte
   offset equal to the storage width times the start index.

The subtraction runs only after the ordering checks. A zero-length
interval inside the string still forms a pointer and calls a
constructor. The entry theorem takes reader and callee obligations
only on the selected paths. In particular, an ASCII source needs no
kind read. A non-ASCII source needs the signed multiplication bound
and both cases need a valid pointer at the selected offset.
