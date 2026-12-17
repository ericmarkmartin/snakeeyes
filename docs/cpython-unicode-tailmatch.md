# CPython prefix and suffix tests

`UnicodeTailClients.wp_client_tailmatch` proves the existing
`search_spec MatchEnd` for the generated Limited API client. The
proof follows the generated call through `PyUnicode_Tailmatch` and
the static `tailmatch` helper to the object headers and data bytes.
`wp_client_tailmatch_storage` gives a direct version for one call
on physical rows.

## Source and control flow

The `unicodetail` mode of `scripts/generate-cpython-runtime`
extracts both functions from the pinned `Objects/unicodeobject.c`.
It checks function types in the pinned translation unit and the
projection. The generated file includes the preprocessed C.
One kind read on the source and three on the substring go through
the existing state-byte accessor. The generator checks those four
sites and compares native code before and after inlining the
accessor. The proof uses the accessor's verified implementation
on the pinned target layout.

`UnicodeTailRoute` connects the enumeration of matches in
`Runtime.Text.search` to the one position CPython visits. The
`UnicodeAdjust` and `UnicodeClip` proofs cover the macro expansions
on signed bounds, including the minimum `Py_ssize_t`. The upper
bound is clipped to the length. A positive lower bound beyond the
end stays beyond the end, so even an empty needle fails there.
A positive direction tests the suffix and every other value,
including zero, tests the prefix.

The worker rejects a range too short for the needle before handling
an empty needle. For a nonempty candidate it tests the first and
last code points in order, short-circuiting on mismatch. With equal
widths it compares the selected bytes. With different widths it
visits only the interior indices and uses the extracted
`PyUnicode_READ` for both operands. The loop invariant records
which code points have already matched and uses the known last
point on exit. Neither case allocates a converted string.

## Memory and linkage

`UnicodeTailStorage.wp_tailmatch_storage` takes two reversible
loans. The first exposes each object's type pointer and the
Unicode subclass flag. The second exposes the two source rows,
including represented character counts, the state byte,
compact or indirect data access and aligned native code units.
`ut_distinct` supplies separate rows. `ut_alias` uses one row
twice, splitting the byte permission for the simultaneous
readers and reassembling the original share on return.
`unicode_same_type` also permits distinct objects to share a
type-flags word. The only extra arithmetic bound is that the
source payload size in bytes fits in signed `Py_ssize_t`.
This suffices for the signed offset and product whenever the
worker evaluates them.

`UnicodeTailApi.ut_inputs` asks the runtime representation to
lend these rows for visible strings and to restore the two
handles and unchanged runtime. The proof also needs the named
generated code entries, including those for the selected
`PyUnicode_DATA` paths. The client contract requires typed
strings. The separate public-wrapper theorem
`wp_PyUnicode_Tailmatch` covers a failed first or second type
check with the corresponding diagnostic obligation and the
signed `-1` result. The formatter remains a service on those
invalid-input paths.

`MemCompare.mem_compare` gives the library call two readable,
equally long sequences of initialized bytes without pointer
provenance. It preserves both fractions and constrains the sign
of the returned C `int` by unsigned lexicographic order.
`UnicodeNativeBytes` proves that equal-width encoded sequences
are equal exactly when their code points are equal. The caller
uses only the zero test, which works for multi-byte characters
even when native byte order and character order differ.
The span loan covers exactly the requested window and excludes
the terminators.

## Library model

`MemCompareEntry.wp_memcmp` discharges the sign contract with a
Caesium byte loop. Each successful read promotes an unsigned byte to
an int. A strict inequality returns immediately. On equality the
loop advances its unsigned index and retains both suffixes, with
the remaining length exactly equal to the bound minus that index.
An empty suffix returns zero without computing either byte address.
The stack frame, address calculation, bound test and index increment
share lemmas with the copy and fill models in `ByteFrame` and
`ByteLoop`.

`UnicodeTailModel.wp_client_tailmatch_modeled` links that function
in place of the library service. `wp_client_tailmatch_self` takes
one concrete typed object, compares it with itself over its entire
length and returns one for any direction. Both the original rows
and the type flags are available afterwards. These theorems concern
the explicit Caesium implementation of `memcmp`. Relating a host
libc binary to the sign contract remains a separate step.

The native tests in `examples/text/check_text.py` compare the
client to the built-in prefix and suffix methods on exact strings
and subclasses. They cover aliasing, embedded zeroes, surrogates,
mixed widths, interior mismatches, extreme bounds and directions,
both type-error positions and reference-count preservation.
