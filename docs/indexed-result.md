# Index results and canonical base conversion

## The mathematical round trip

`Runtime/BaseDigits.v` writes the magnitude of an arbitrary integer in
base 2, 8, 10 or 16. It reuses the lowercase alphabet from the field
formatter. The recursion budget comes from the magnitude's bit length.
`digits_canonical` proves that the digits are nonempty, belong to the
radix, evaluate to the magnitude by repeated multiplication and addition,
and have a leading zero only for zero.

`Runtime/BaseLiteral.v` adds the sign and the lowercase `0b`, `0o` or
`0x` prefix. The decimal case has no prefix. `parse_literal` and
`round_trip` prove that `LongLiteral.parse` and `LongLiteral.evaluate`
with radix zero recover the exact structure and mathematical value.
These proofs cover zero, negative numbers and integers wider than a C
word.

`Runtime/BaseRoundTrip.v` proves the literal is nonzero ASCII and is
unchanged by UTF-8 encoding. `parsed_round_trip` relates this result to
a **successful** `PyLong_FromString` effect with radix zero. The whole
literal is consumed and the digit limit passed. Its result has the
original integer payload under the parser's `faithful` condition.
`trusted_parser` supplies this automatically for binary, octal and
hexadecimal or for at most 6000 decimal digits. Larger decimal input
may require a fact about the installed parser helper. Syntax correctness
alone does not imply that allocation or conversion succeeds.

## Dispatch boundary in CPython 3.13.15

The pinned `Objects/abstract.c` functions `PyNumber_Index` and
`PyNumber_ToBase` both use `_PyNumber_Index`. The former converts a
subclass result to an exact integer. The latter validates the radix
first and passes the acquired object directly to `_PyLong_Format`.
That temporary is still live during formatting.

In `Objects/longobject.c`, `long_to_decimal_string_internal` can
reject the conversion during its digit-limit precheck. With
`WITH_PYLONG_MODULE` and more than 1000 internal digits it otherwise
delegates to `pylong_int_to_decimal_string`. The latter imports
`_pylong` and calls `int_to_decimal_string` on the acquired object.
It checks the Unicode type of the result. The helper can return a
string containing arbitrary characters, including an embedded zero.

`examples/conversion/check_conversion.py` installs such a replacement
*during* `__index__` in the pinned interpreter. It observes the
temporary subclass in the helper, then its finalizer. The test checks
both sides of the 1000-digit boundary, hexadecimal bypass, rejection
of a non-string result and precheck failure. A `finally` clause
restores the original function and digit limit. The test exercises the
pinned build configuration. The mathematical writer and parser proofs
are independent of this configuration.

## Object and exception lifetimes

`Runtime/IndexedResult.v` keeps the temporary object, its numeric value
and the world after acquisition together. `methods_payload` supplies
the observation needed by the two operations when acquisition uses the
existing method lookup, warning and validation protocol.

* `public_index` transfers an exact integer's root directly. For a
  subclass it constructs an exact integer, then releases the old root.
  If construction fails, the same cleanup runs with the error pending.
  `index_raised` identifies acquisition and copy failure separately.
* `to_base` rejects invalid radices before acquisition. Its formatter
  receives the acquired object and value. The temporary is released
  with the formatter's pending error, if any. `base_value` recovers
  the Unicode payload and `canonical_value` recovers the precise
  spelling given a known acquisition and evidence at that point.

A formatter chooses its decimal worker boundary in bits.
`cpython_threshold bits_per_digit` supplies the pinned setting.
`canonical_at` holds automatically for nondecimal bases and for
decimal inputs below that boundary. Above it a canonical claim
requires a fact about the formatter behavior on that object in the
world **after** acquisition. A callback can change the helper in the
meantime. The predicate covers any further callbacks in helper lookup
and execution. An untrusted helper may return any Unicode string.
This abstract relation leaves allocation and digit-limit failures to
the rendering service. `preserves_copy` and `preserves_text` specify
what a still-owned output keeps across temporary release, leaving
other state free to change.

`Iris/IndexedResult.v` composes the acquisition, exactness test,
construction, formatting, diagnostics and release bindings. Each
success produces its own root, also when the result aliases the input.
`publish_index` and `publish_base` close the receiver loan and transfer
the result root to the caller's handle representation. Realizability
follows from that of the corresponding primitive bindings.

`Runtime/IndexedProjection.v` gives sufficient conditions for the
original conversion interfaces. In particular, the abstract
`format_integer` step must cover formatting *and* cleanup, and
`index_value` records the world before formatting. A model that
always finalizes the acquired object before formatting needs a
separate justification for that change in order.

`CAPI/IndexedResult.v` specializes these contracts with C pointers,
a signed radix argument and a nullable new reference.
`examples/conversion/IndexedResult.v` verifies both generated
forwarders, including exact-result transfer, subclass copy, error
cleanup and precise spelling on the trusted path.

## A composed C client

`client_base_roundtrip` in `examples/conversion/conversion.c` formats
its argument with `PyNumber_ToBase`, borrows the UTF-8 buffer with
`PyUnicode_AsUTF8AndSize`, then calls `PyLong_FromString` in radix
zero. On either exit from the UTF-8 or parsing step it releases the
text with `Py_DecRef`. A failed initial conversion returns immediately.

`Runtime/RadixRoundTrip.v` expresses this composition with `chain` and
`cleanup`. Its `failure` theorem separates the three possible failing
stages and records which releases run with the error pending.
`returned_integer` needs a spelling guarantee after acquiring the
index, a parser guarantee at the start of parsing, agreement between
the formatter and Unicode payloads, and preservation of owned results
across cleanup. The UTF-8 argument works for both a cache hit and a
new encoding. Valid ASCII avoids any assumption about the active error
handler. The nondecimal proof requires no Python helper trust.

A second runtime call while holding a buffer requires a lifetime
argument. The ordinary UTF-8 reader lends a fraction that must be
returned to recover the interpreter. `Iris/RetainedBuffer.v` adds
`trade`, an explicit obligation to exchange that loan for a loan
backed by an owned object. One way to discharge it is to close the
first loan and reopen the same cache using the retained object.
The parser can now call back into the interpreter while the text root
is unavailable for release. Returning the last borrowed bytes
recovers that root before the final decrement.

`CAPI/TerminatedPrefix.v` exposes a fractional C string through the
first zero byte and sets aside the remaining bytes. Its closing wand
reconstructs the exact original sized loan. `Iris/RadixRoundTrip.v`
uses the existing UTF-8, string parser, and temporary-reference rules.
`CAPI/RadixRoundTrip.v` provides the pointer and ABI instantiation.
`CAPI/CheckedPointer.v` and `examples/conversion/Proof.v` verify both
pointer tests, storage, calls and all return paths of the generated
body. Theorems in `examples/conversion/RoundTrip.v` include
`wp_value`, `wp_nondecimal`, `wp_view_failure` and `wp_parsed`.
They assume the declared API contracts, including the extra buffer
lifetime guarantee.

The native test supplies an index temporary whose finalizer replaces
`_pylong.int_from_string`. Parsing 6001 decimal digits then runs the
replacement while the formatted Unicode subclass is still live.
Separate cases check a hexadecimal prefix followed by a zero byte,
a Unicode encoding failure and a malformed integer. Each observes
text finalization after its last use and restores both helpers and
the digit limit.

### One way to discharge the lifetime obligation

`CAPI/RetainedCache.v` proves `anchored_trade` for a stable
immutable cache. Each text root reserves a fraction of the actual
terminated bytes. `from_full` can initialize the runtime's and the
root's fractions from one allocation. `split_cell` splits an existing
fraction again for an additional reader. Opening the root's fraction
provides the UTF-8 loan and its restoring wand. The parser returns
the fraction, allowing the owner to be recovered before release.

`stable` requires successful UTF-8 views for an object identity to
agree with its reserved slot. `ready_stable` derives this for
preexisting cache entries, such as immutable inline ASCII data.
A lazily allocated or replaceable cache needs a separate proof of
`trade` if the root cannot reserve that slot in advance.
`examples/conversion/Cached.v` applies this representation to the
generated body for an existing integer in a nondecimal base. Even
on an integer subclass the stored payload determines the value
without invoking its `__index__` override.

## A graph-backed replacement and two independent roots

`Runtime/IndexedPool.v` gives a small graph with a class dictionary
containing `__index__`. The method returns the designated integer
subclass. The fixture reserves identities for an exact copy, spelling
objects and exception values. Its payload tables model a fixed
integer and a Unicode receiver. A plan controls warning promotion,
copy failure and whether the method replaces the decimal worker.
The history records the callback, warning, copy, rendering, invalid
radix diagnostics and the indicator visible at each release.

`Runtime/IndexedObservation.v` calculates both result and history.
With `alias_plan n` the formatter is initially trusted. For
`abs(n) >= 2^30000`, the callback replaces it before rendering
begins. The helper returns the original receiver, whose underlying
Unicode data is `"0xff\0y"`. `alias_trace` proves that the output
escapes the canonical guarantee. `Runtime/IndexedAlias.v` then shows
that a successful run of the composed client has integer payload
**255**, different from the acquired value. The zero terminates the
parser input after the hexadecimal digits.

`Iris/IndexedAcquisition.v` implements the lookup, integer inspection,
retention, subclass validation, warning and cleanup using the object
authority and a history cell. `Iris/IndexedObservation.v` implements
the other services, proves both public handle contracts and proves
that their bindings can run. `Iris/IndexedRuns.v` starts with a closed
heap and executes them. Releasing the aliased result leaves the
original source root intact. Copying a subclass once and applying
`PyNumber_Index` twice more yields three independently owned roots
to the same exact integer.

`examples/conversion/ObservedResult.v` specializes the generated C
wrappers to those effects. The pointer equality claim additionally
requires an address interpretation shared by the input and output
handles. The composed theorem uses the UTF-8 and parser services
specified above. The graph implementation here supplies the two
index operations. It leaves the physical C boundary and the parser
implementation separate.

The native `check_spelling_alias` case observes receiver identity,
reference counts before and after releasing the result, finalizer
order and the noncanonical round trip under the pinned interpreter.
It also checks repeated reuse of an exact copy and a warning promoted
to an exception before the formatter can run.
