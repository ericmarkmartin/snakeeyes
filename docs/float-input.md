# Sized floating-point input

The numeric backend and the wrapper have different end checks. In
CPython 3.13.15, `float_from_string_inner` in
`Objects/floatobject.c` calls `PyOS_string_to_double` with an end
pointer and no overflow exception. Trailing spaces are still present
in the backend's input. The wrapper compares the cursor against the
end **before** those spaces. It also knows the input length even
when an embedded NUL hides bytes from the backend.

## Lexical and value guarantees

`Runtime.FloatWords` models `_Py_string_to_number_with_underscores`
from `Python/pystrtod.c`. A mark before the first NUL selects the
scratch path. The `placed_iff` theorem characterizes every underscore
by its two adjacent ASCII digits. On that path a NUL anywhere is
invalid. The ordinary path also rejects a NUL by exact end matching.

`Runtime.FloatSyntax` proves that the shared backend scanner
`DoubleText.scan_input` never consumes the question mark at which
the Unicode decimal transformation can stop. A successful parse
therefore accounts for the entire original string, including
characters that initially required decimal conversion. See
[the Unicode table and integer conversion](long-input.md).

`Runtime.FloatToken.spelling` characterizes legal input using this
same scanner after removing separators and trimming whitespace. A
decimal token obtains its value from the existing opaque rounding
function applied to precisely the token. Signed infinity and NaN
use the corresponding opaque constructors. This model proves no
floating-point arithmetic or rounding algorithm. In particular
`-1` is a successful spelling of the value used by the C error
convention, and a decimal overflow can yield infinity.

## Failure and ownership

`Runtime.FloatInput.bytes_returned` proves equivalence to a legal
spelling together with the effects needed to reserve scratch space,
box the result and free storage on that path. The actual order of
these effects and the final world matter. `bytes_payload` exposes
the value after freeing under an explicit preservation hypothesis.

`inner_raised` separates all-whitespace input, an end mismatch and
a boxing failure after a complete match. A backend allocation failure
rewinds the cursor to zero, so the mismatch branch replaces that
exception while formatting the original object. Scratch allocation
failure occurs earlier and bypasses the parser. A misplaced underscore
frees the scratch block **before** rendering a diagnostic. An error
in the inner parser keeps it alive through rendering. Rendering may
invoke Python and raise a different exception.

`Iris.FloatInput.implement_bytes` builds the portable binding from
a prefix parser, boxer, diagnostic operation and allocator pair.
The successful reservation supplies a resource indexed by the full
size including the terminator. Both exits consume it. Only a successful
box supplies a result root and the receiver loan is independent.
The realization theorem is conditional on realizable component
bindings. These are runtime contracts and composition results.

The generated `examples/floating/floating.c` client invokes
`PyFloat_FromString` directly. Its CPython tests cover separator
placement, Unicode normalization, embedded NULs, signed specials and
a string subclass whose `__float__` must be ignored and whose
`__repr__` raises during error handling.

## Selecting the input and verifying the C wrapper

`Runtime.DecimalSurface` and `Iris.DecimalSurface` share the initial
storage projection, ASCII retain and non-ASCII allocation between
integer and float conversion. Both direct bytes and bytearray inputs
have a sized spelling. Other objects can be exporters. The float
route retains the ASCII reference through the entire parse, including
any diagnostic callback. `Iris.RetainDuring` proves the ownership
pattern once for arbitrary input and temporary types.

`Runtime.FloatText.complete` proves that a successful sized read
admits a legal spelling, excludes every embedded zero and preserves
the original character count through decimal transformation.
`sized_known` obtains the precise opaque payload if scratch and
temporary release preserve it. `Iris.FloatText.public_input` resolves
a receiver loan and publishes a fresh result handle. The export path
here has a separate service contract.

`CAPI.FloatText.input_equiv` identifies the language-independent
contract with the C call, including the pending exception and owned
result. `input_refines` recovers the original `Floating.parse_spec`
when the old parser relation includes these effects, the buffer route
boxes a float and release preserves the payload. The more detailed
contract can also stand alone. `examples/floating/Input.v` verifies
the generated C wrapper, rules out success for a malformed exponent
and gives exact conditional payloads for ` -1 ` and `\u2003-٤_２\u00a0`.
The mixed-script example uses U+2003 and U+00A0 around the number.

## Active exporters

`Runtime.BufferKeep` describes acquisition of a simple export followed
by a private bytes snapshot. The worker uses the saved spelling and
can render the original exporter. A successful copy survives the whole
view release, with its own reference dropped last. If the copy failed,
only the view needs releasing. A failed acquisition has no view to
release and its exception is replaced by the wrapper's diagnostic.

`Iris.BufferKeep.implement_copy_binding` derives this sequence from a
local descriptor, a registration ticket, the snapshot and object
operations. The receiver loan, view and private copy are distinct
resources. The view is returned cleared. The copy remains protected
through a release callback even if the worker fails. Both cleanups
preserve the pending exception.

`Runtime.FloatBuffer` specializes this rule to the float parser.
`saved_payload` ties the returned opaque value to the bytes sampled
**before** the callbacks. It makes no claim about the final exporter
contents. The payload projection assumes its stability across scratch,
view and temporary cleanup. Excluding success for embedded NULs
requires none of these preservation hypotheses.

`Iris.FloatBuffer.implement_parse` composes all three input paths.
`examples/floating/Buffer.v` proves callback ordering in the generated
C client under exact service effects and handles failure of the private
copy allocation. The native exporter changes its bytes in `__repr__`
and replaces `__release_buffer__` before it runs. The regression also
checks unraisable release errors on both exits, including a pending
exception raised by the renderer. The test restores the process hook.

## A concrete Iris implementation

`Runtime.FloatScene`, `FloatService` and `FloatCases` reuse the
[integer exporter's graph](number-buffer.md) and its proxy. The
example's arithmetic oracle names values by tokens. It has a reserved
float object for the spelling `037`. Every other boxing request takes
the allocation-failure exit. The implementation is deliberately
finite and makes no claims about CPython's allocation policy or
IEEE arithmetic.

Each case starts with one root for the exporter and an empty
registration table. `Iris.FloatCases.all_outcomes` constructs the
authorities and executes the composed binding, proving the receiver
survives, the return or pending error is rooted, and the final graph
and descriptor table agree with the selected trace. `abstract_api`
also realizes the prior opaque parser contract.

* A good input boxes its value and preserves it through an unraisable
  release error. Dropping the copy follows release.
* Refusal installs a fresh type error. Copy allocation failure closes
  the descriptor with the allocation error pending.
* A malformed high byte causes a backend error. Rendering the original
  value replaces both the release method and the exception. The new
  release hook raises, and the renderer's exception survives.
* The hidden-suffix input has 6001 digits followed by NUL and more
  bytes. Rendering changes the first eight bytes and the release
  method while the ticket is registered. Release sees the new bytes.
* The same 6001 digits without the suffix are valid. The finite pool
  has no corresponding boxed object, so boxing fails.

`Iris.FloatService.execute_worker` also realizes the scalar worker
on arbitrary input with a fresh exclusive size ticket when an
underscore is present. The two corollaries exercise a valid separator
and a trailing mark. `examples/floating/Scene.v` derives the exact C
wrapper result in all six export cases under the C entry contract.
The graph implementation and generated client share the abstract
specification. This does not verify the CPython C parser body.
