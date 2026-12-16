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

## The API and the generated client

`UnicodeSliceRoute.ul_action` identifies the dispatcher's branches
with `Runtime.Text.substring`. The pure relation starts with the
negative-index error. CPython tests for a whole string first. A whole
slice always has two nonnegative original bounds, so the results
agree even when the source is empty. The proof also derives the exact
`Runtime.Slices.segment` for the remaining cases.

`UnicodeSliceClients.wp_client_substring_api` proves the existing
`CAPI.Text.substring_spec` for the generated Limited API
`client_substring` wrapper in `examples/text/text.c`. It uses the extracted
dispatcher, the existing character storage readers and these
obligations.

- `ul_rows` lends a compact or indirect storage row. It includes the
  signed total byte bound and alignment for the original code units.
  A proper slice splits the payload at the true byte offsets. Only
  the selected span is passed to a constructor, with the source's
  original permission fraction. No trailing zero is required at the
  end of that span. The loan closes around the constructor's
  resulting world, including exception paths.
- `ul_builder` describes the lower-level ASCII or kind-specific
  constructor on that borrowed span. It must return the source bytes
  and implement `Runtime.Text.build` for the selected code points.
- The whole-slice branch executes `unicode_result_unchanged` with
  `Py_IS_TYPE`. The type loan ties pointer equality to
  `exact_string`. The exact branch calls the extracted `_Py_NewRef`
  and `Py_INCREF` with the argument count protocol. The subtype
  branch uses a separate `_PyUnicode_Copy` contract.
- The empty shortcut uses the extracted singleton accessor and the
  same `text_cache` ownership protocol as ordinal conversion.
  `ul_report_index` supplies the negative-index service from the
  pinned `PyErr_SetString` and its literal-conversion dependencies.

The native tests compare all pairs of short nonnegative bounds and
the largest signed bound against Python slicing. They check negative
extremes, embedded zeros, lone surrogates, slices that can narrow the
storage width, identity of whole exact strings and reference balance.
A subtype raises if CPython tries its Python length, indexing or
string conversion methods.

## Constructors on borrowed spans

`UnicodeKindDispatch.wp_PyUnicode_FromKindAndData` proves the
extracted switch, including its precedence rules. A negative size
uses the ValueError setter before the kind is tested. At nonnegative
sizes the valid kinds call the one-, two- or four-byte helper.
Every other kind uses the SystemError setter. Both setters must
supply their own exception effects. A substring obtains its kind and
nonnegative count from its storage row, so these two setters are
unreachable on that path.

`UnicodeFromASCII.wp__PyUnicode_FromASCII` proves the extracted
ASCII constructor. It returns the original source share unchanged.
A singleton loads exactly the first byte and indexes
`get_latin1_char`. Every other size enters `PyUnicode_New`, which
selects compact ASCII with maximum character 127. On success
`PyUnicode_DATA` supplies the destination for the modeled `memcpy`.
The copy covers the substring only. The allocator already installed
the trailing zero. Size zero still loads the singleton state and
performs a zero-length copy, so both pointers must be valid there.

`UnicodeSliceConstructors.wp_client_substring_constructors` links
both of these bodies to the generated client and its original API
contract. An ASCII row supplies three loans, covering the cache,
empty-object header and allocation resources. A positive allocation
uses the extracted object allocator dispatch, initialization and
reserve-backed failure path. The malloc callback remains a premise.
`UnicodeSpanReserve.uk_funding` connects the physical count and
exception resources to the caller's world. It requires the world's
publication step only after a complete string has been initialized,
or the failure step with the recovered exception state. The caller
also supplies the same whole-string and diagnostic services as
before. A non-ASCII row provides the selected UCS constructor
contract for its original width. The destination may be narrower.
