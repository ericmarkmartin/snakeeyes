# Parsing object arguments

[ParseArgs](../theories/Runtime/ParseArgs.v) models the `O` format unit
in CPython 3.13's `Python/getargs.c`. A successful conversion writes a
borrowed reference to the original object. Passing Python `None` writes
the address of `None`. Omitting an optional argument leaves the C slot
alone, even when its previous bytes were uninitialized.

## Positional input

[Argument slots](graph-arguments.md) follow successful writes, stale
borrows and promotion with a graph-backed implementation of the
object-only parser. A client can initialize its output to the argument
tuple itself, then retain either that fallback or the supplied item.

* `PyArg_Parse` treats its input as one object. With `O`, a tuple input
  produces the tuple itself. The compatibility path checks the minimum
  and maximum counts and rejects the newer optional form.
* `PyArg_ParseTuple` and `PyArg_VaParse` read tuple elements. A bad
  tuple or argument count rejects the call before any output changes.
  `tuple_equiv` connects their object-only action to
  `PyArg_UnpackTuple` at the same bounds.
* `PyArg_UnpackTuple` accepts a nullable diagnostic name and explicit
  nonnegative ordered bounds. The caller provides space for the maximum
  count. Only the actual tuple elements are written.

The format profile has required units followed by optional units after
`|`, with a possible function name or error message suffix. Up to eight
units fit the implementation's local cleanup array. The count bound
excludes a separate allocation failure. The model records the reason for
an error and delegates exception construction to the runtime. It assumes
valid initialized tuple elements and a stable view of their addresses.

### Single-object formats

[The compatibility rule](../theories/Runtime/ParseSingle.v) uses the
same units and cleanup engine as the tuple parser. Zero units accept
only a null argument. One required unit accepts the object itself.
A missing required object raises a wrong-count error. Optional or
multiple inputs raise the old-style format error even if the supplied
object is a tuple of exactly the right length. These rejections precede
conversion. `single_equiv` proves agreement with the original object
contract, including untouched output words.

[The Iris proof](../theories/Iris/ParseSingle.v) assumes a format reader
and null test. It lends the input handle to the converter on the
one-object path and requires no conversion permissions on a rejected
call. The [Caesium binding](../theories/CAPI/ParseSingle.v) counts C
pointers separately. For example, `O!` takes a type and an output
pointer but still consumes a single input object.

[The client proofs](../examples/parse_single/Proof.v) cover truth
conversion and type checking. A three-pointer call with `pO!` fails
before truth conversion. The [native tests](../examples/parse_single/check_parse_single.py)
use a predicate that raises to check both the early rejection and the
successful truth test on a tuple containing that predicate.

### Nested sequences

A parenthesized group takes one argument. In `(p(p))`, the outer
sequence must have two members. The parser tests the first member's
truth, then expects the second member to be a one-item sequence. The
caller passes two `int *` destinations in order. The two
[generated clients](../examples/parse_nested/Proof.v) use this layout
with `PyArg_Parse` and `PyArg_ParseTuple`. The latter takes a separate
one-element argument tuple.

[The group rules](../theories/Runtime/ParseGrouping.v) check the
sequence protocol, exclude bytes and measure each group once. Every
lookup consults the current world. Each successful lookup supplies an
owned temporary. After its entire conversion, the parser drops that
reference before reading another member. In the
[native tests](../examples/parse_nested/check_parse_nested.py) this
drop runs a finalizer that changes the second member. The
[success theorem](../theories/Runtime/ParseGroupTruth.v) gives both
directions of the correspondence between the parse and that order
of calls. [Flat equivalence](../theories/Runtime/ParseGroupTuple.v)
recovers the ordinary conversion rules for one level of grouping when
the member reads and temporary releases are observationally stable.
It requires evidence at each reachable prefix, including after callbacks.

A failed size or truth call leaves its own exception pending. A failed
member lookup clears the original exception, unwinds the enclosing
temporary references and reports a new diagnostic. Only then does the
parser run the registered cleanups. [The failed lookup proof](../theories/Runtime/ParseLostItem.v)
tracks the path `[1, 0]` even if clearing, releasing or reporting changes
the world. In `(p(p))` the earlier flag remains written. In
[`(s*(p))`](../examples/parse_mixed/Nested.v) the earlier registered
buffer is released and its owner field cleared. Both leave the later
integer untouched. The [native buffer test](../examples/parse_mixed/check_parse_mixed.py)
checks that the inner sequence's finalizer still sees an active export.

[The Iris program](../theories/Iris/ParseNested.v) composes the
[access rules](../theories/Iris/ParseGroupAccess.v) with a
[recursive traversal](../theories/Iris/ParseNestedWalk.v) and the same
cleanup receipts as flat parsing. It assumes a decoded format and
bindings for the primitive operations. The [Caesium binding](../theories/CAPI/ParseNested.v)
projects the destinations into a flat variadic tail. The profile admits
one required outer group, at most 29 levels including the outer group,
at most eight conversion units and a representable immediate member
count for each group. A group may be empty. The examples select `p`
and `s*`, whose failures install an exception. A unit that only supplies
an error message needs the delayed diagnostic case. Borrowed outputs
would also need evidence that their owners survive temporary release.

## Ownership

The [Iris contract](../theories/Iris/ParseArgs.v) returns the input
loans and the output storage on both paths. Only successful writes yield
live borrows. The [Caesium binding](../theories/CAPI/ParseArgs.v)
uses exclusive pointer-sized cells and preserves each untouched word.
The caller can supply arbitrary previous contents of the right size.
`write_position` and `unwritten_position` describe individual words.

The [client proof](../examples/parse_args/Proof.v) follows a stack slot
from allocation through `PyArg_ParseTuple` to `Py_XNewRef`. The success
path reads the slot and obtains a strong reference to the sole element.
The failure path returns null with the exception pending and never reads
the slot. The [native tests](../examples/parse_args/check_parse_args.py)
drop the tuple, then check the lifetime of the returned object with a weak
reference.

The [variadic projection](variadic.md) specializes the direct calls.
For `PyArg_VaParse`, the pinned implementation uses `va_copy`. The
original cursor is returned active on both paths. A native observer
checks this by reading the output pointers after the call.

[The mixed cursor rule](../theories/CAPI/ParseCursor.v) uses the
tuple parser's logical contract with a separate loan for the cursor.
[The `pO!` example](../examples/parse_args/Mixed.v) passes an `int *`,
a `PyTypeObject *` and a `PyObject **`. It uses the same generated
`client_tuple_v` as the object-only proof. The [conversion relation](../theories/Runtime/ParseRetype.v)
checks the second argument's actual type in the world left by the
truth callback. A failed type check leaves the Boolean written and
the pointer untouched. If the callback raises, neither output changes.
The [native test](../examples/parse_args/check_parse_args.py) changes
`__class__` during truth conversion and checks all three cursor entries
on success and failure.

## Keywords

[`PyArg_ParseTupleAndKeywords` and `PyArg_VaParseTupleAndKeywords`](../theories/Runtime/ParseKeywords.v)
use the same output protocol. The name array has empty strings for
leading positional-only parameters, distinct nonempty UTF-8 names for
the rest and a separate null terminator. A `$` boundary following `|`
marks optional keyword-only parameters. A null keyword dictionary is
allowed.

The stable dictionary model uses distinct string keys and inert
comparisons between non-string keys and strings. The model
allows key construction to fail at each lookup, including the check
for duplicate arguments. Exception construction also accounts for
failures while formatting an error.

[Reentrant keyword lookup](keyword-effects.md) handles comparisons
that execute Python and mutate the dictionary. A later comparison
can remove the last owner of a value already written into a borrowed
output slot. [An independent root](keyword-effects.md#keeping-the-second-output)
allows a client to promote the value safely after the call.

The order in [`Python/getargs.c`](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L1487-L1756)
matters for callers that recover their C storage after a failed call.

| Format and names | Inputs | Output changes | Result |
| --- | --- | --- | --- |
| `OO`, x y | two positional and one keyword | none | too many arguments |
| `O\|$O`, x y | two positional | first | too many positional arguments |
| `OO`, x y | x positional and x by name | first | missing y |
| `O\|O`, x y | x positional and x by name | first | duplicate x |
| `O\|OO`, x y z | x positional and z by name | first and third | success |

[`run_sparse`](../theories/Iris/ParseKeywords.v) and
[`wp_sparse`](../theories/CAPI/ParseKeywords.v) prove the last row
including failure during either dictionary lookup. The original second
word is preserved in every case. A lookup error keeps the original
third word too. A written pointer on failure carries no liveness claim.

The [generated clients](../examples/parse_keywords/Proof.v) cover
direct and cursor calls. The [native check](../examples/parse_keywords/check_parse_keywords.py)
examines all placements of the required, positional-only and
keyword-only boundaries in two- and three-output examples. It compares
all outputs, even when the call raises, and exercises a non-ASCII
parameter name.

### Mixed keyword units

[The mixed parser](../theories/Runtime/ParseSparse.v) combines the
keyword rules with the conversion and cleanup rules below. It uses a
[plan](../theories/Runtime/ParseSchedule.v) that records supplied
arguments, holes and a possible diagnostic. If a conversion raises,
its exception takes precedence over a later keyword error. Otherwise
the diagnostic runs in the state left by the conversions. Both paths
run registered cleanups in argument order.

[The Iris implementation rule](../theories/Iris/ParseSparse.v) assumes
stable input loans, inert lookups apart from the modeled errors and
access to the selected arguments through cleanup. It allows the lookup
and conversion code to run incrementally. The proof sets aside the
destinations for omitted arguments and returns each one untouched.
[The Caesium binding](../theories/CAPI/ParseSparse.v) checks the
number of actual C arguments for each format unit and uses the same
list of destinations for direct calls and typed cursors.

[Dynamic rollback](keyword-rollback.md) follows each comparison, conversion
and temporary release in the current world. Its stable specialization
recovers the earlier contract. A [generated client](keyword-rollback.md#saving-the-return-value-before-release)
saves a result before releasing a view, so a release callback that
overwrites the output cannot change the value returned to the caller.

Two equivalences connect these rules to the earlier parsers.
[An all-`O` format](../theories/Runtime/KeywordObjects.v) agrees with
the object-only result in both directions, including writes on failure.
With no keyword dictionary and an admissible number of positional
arguments, `positional` reduces a mixed call to the ordinary conversion
relation.

The [generated clients](../examples/parse_sparse/Proof.v) pass
`s*|O$p` or `s*|O!$p` with a positional buffer provider and a
keyword-only predicate. The optional middle argument is absent.
For `O!`, skipping the unit consumes two variadic arguments, the
type pointer and the output pointer. The [cursor proof](../theories/CAPI/SparsePinned.v)
checks their types and order and returns the original output word.
The [pointer classification](../theories/CAPI/ParseTail.v) describes
the supplied arguments on this ABI. It does not give a portable C
semantics to every `va_arg` in CPython's skip code.

[The transaction proof](../theories/Runtime/SparsePinned.v) covers both
an ordinary call and one that also supplies a duplicate of the first
argument. The following cases assume the first buffer acquisition
succeeds. The view remains active during truth conversion.

| Last operation | Predicate output | Buffer at return | Error |
| --- | --- | --- | --- |
| A lookup fails before truth conversion | Original word | Released | Lookup error |
| Truth conversion raises | Original word | Released | Callback exception |
| Duplicate check lookup fails | Boolean written | Released | Lookup error |
| Duplicate found | Boolean written | Released | Duplicate diagnostic |
| No duplicate | Boolean written | Active | None |

The [native checks](../examples/parse_sparse/check_parse_sparse.py)
exercise both direct and cursor calls, including a callback that writes
through an alias and tries to resize the exported bytearray. They check
the identity of a raised callback exception and the release order.
Lookup allocation failures are covered by the proof.

## Converters and cleanup

A flat `PyArg_ParseTuple` format can ask a user-supplied function to
convert an argument. Each `O&` consumes a function pointer of type
`int (*)(PyObject *, void *)` and a destination of type `void *`.
[The unit model](../theories/Runtime/ParseUnits.v) separates three stages.

1. Validate the tuple and the minimum and maximum counts. A rejection
   leaves all destinations unchanged. The proof `preflight_unpack`
   relates this check to the existing unpacking model.
2. Visit the supplied arguments left to right. A zero result stops at
   that destination. A nonzero result succeeds. Exactly
   `Py_CLEANUP_SUPPORTED` registers a cleanup for that destination.
3. On success the caller keeps the outputs. On failure, visit the
   registered destinations in their **original order**. Each cleanup
   calls the same converter with a null object pointer. The return code
   is ignored. An omitted optional argument receives no calls.

[The Iris implementation](../theories/Iris/ParseUnits.v) proves the
parser contract from a tuple check and individual converter contracts.
A successful converter that registers cleanup supplies the proof needed
to call it. The destination stays under exclusive control until the
parser finishes. The profile requires that a failed converter sets an
exception, a successful one leaves the indicator clear, and cleanup
preserves the pending error. Each step can change the world. A failed
destination has its own postcondition, which can differ from a skipped
one. The flat profile covers at most eight units. Nested sequences and
larger formats need additional storage rules.

[The object specialization](../theories/Runtime/ParseObjects.v) proves
`object_equiv` for any tuple length and ordered positional bounds.
The original `O` results agree with the general model after padding
untouched slots to the full output count.

### Two filesystem paths

[The filesystem converters](path-conversion.md) each publish a strong
reference and request cleanup. [The implementation rule](../theories/Iris/ParseConverters.v)
uses their ordinary call and cleanup contracts to implement the unit
protocol. [The client](../examples/parse_converters/Proof.v) passes both
functions and their destinations to `PyArg_ParseTuple`.

| Inputs with format `O&O&` | First output | Second output | Result |
| --- | --- | --- | --- |
| A bytes path and a text path, both without embedded NULs | Owned bytes | Owned text | 1 |
| Same first input, embedded NUL in the text path | Cleared to null | Original word | 0 with a pending error |
| First conversion fails | Original word | Original word | 0 with a pending error |

In the second case `wp_rollback` follows the temporary text release and
then the registered bytes release, with the same exception pending in
both calls. [The native tests](../examples/parse_converters/check_parse_converters.py)
exercise all cleanup patterns in a three-argument converter, optional
arguments, counts outside the accepted range, and finalization of a path
result when a later `__fspath__` raises. The proofs verify the generated
clients against the parser contract. The extracted CPython implementation
of `Python/getargs.c` remains outside these results.

## Type checks before borrowing

`O!` takes a `PyTypeObject *` and a `PyObject **`. It tests the
argument's actual type with `PyType_IsSubtype`, bypassing the dynamic
`__instancecheck__` and `__class__` protocols. The caller supplies a
live type reference. A match writes a borrow of the original object.
The single-pointer formats `S`, `Y` and `U` accept bytes, bytearray and
Unicode payloads respectively, including those of subclasses. No
conversion method runs.

[The pure guard rules](../theories/Runtime/ParseGuards.v) use the same
type and string observations as the other runtime operations. [The Iris
rules](../theories/Iris/ParseGuards.v) implement an individual unit by
testing, then either writing the output or raising the diagnostic. The
[variadic binding](../theories/CAPI/ParseProfile.v) restricts each
fixed import to its C argument shape. For example, `O!S` uses three
variadic arguments even though it consumes only two tuple elements.

The [clients](../examples/parse_guards/Proof.v) show two different uses.

* `wp_checked_hold` accepts a one-element tuple. It promotes a matching
  object before the tuple can be released. Rejection returns null with
  the error pending, without reading the uninitialized stack word.
* `wp_second_rejected` proves that an `O!S` call can write the first
  pointer and raise on the second. The caller recovers the address
  written in the earlier world. A proof of liveness in the current
  world is required before using it.

[Native checks](../examples/parse_guards/check_parse_guards.py)
use a metaclass and an apparent class property that would raise if
invoked. They also check a retained result after the tuple is gone,
subclasses, skipped optional arguments and both output words on failure.

## Scalars

The [scalar relations](../theories/Runtime/ParseScalars.v) model fourteen
flat positional units from the pinned
[CPython parser](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L613-L840).
An optional unit can leave its destination untouched. A conversion
failure preserves both the old value at the failing destination and
earlier successful stores. The format and the variadic arguments must
agree, including the pointer types of any skipped units.

| Unit | Destination on this LP64 target | Conversion |
| --- | --- | --- |
| `b` | `unsigned char *` | Check 0 through 255 after conversion to long |
| `h`, `i` | `short *`, `int *` | Check signed width after conversion to long |
| `B`, `H`, `I` | `unsigned char *`, `unsigned short *`, `unsigned int *` | Accept the index protocol and keep 8, 16 or 32 low bits |
| `l`, `L` | `long *`, `long long *` | Check the signed 64-bit range |
| `k`, `K` | `unsigned long *`, `unsigned long long *` | Require a real integer, then keep 64 low bits |
| `n` | `Py_ssize_t *` | Acquire an index result, read its signed size and release it |
| `p` | `int *` | Test truth, then store 0 or 1 |
| `c` | `char *` | Copy one byte from bytes or bytearray |
| `C` | `int *` | Read one code point from a Unicode object, including an isolated surrogate |

The [variadic projection](../scripts/project-varargs.py) checks pointer
types with the native compiler. In particular, a `long *` cannot take
the place of a `long long *` even though both cells have eight bytes.
The [Caesium binding](../theories/CAPI/ParseScalars.v) describes a
`char` cell by its eight stored bits. The proof does not promote that
byte to a signed C integer.

[IndexedInteger.v](../theories/Runtime/IndexedInteger.v) connects to the
existing method-based index protocol. The conversion to long drops an
index temporary before reporting overflow. The long long and signed size
conversions can set the indicator first. A dedicated
[CPython probe](../examples/parse_scalars/probe.c) returns a short-lived
integer subclass from an index method and observes the pending error at
deallocation. The deprecation warning is ignored for this experiment.

[ParseStore.v](../theories/Iris/ParseStore.v) frames the destination
across the computation and writes it only on success.
[The scalar implementation rule](../theories/Iris/ParseScalars.v)
derives the `p` and `n` conversions from truth testing, index acquisition,
size reading and release. Other units use individual conversion contracts.
This proves the composition given those primitives and the tuple check.

In [the generated clients](../examples/parse_scalars/Proof.v),
`client_read_scalar` reads a stack local only after a successful parse.
A successful `i` conversion may return the same −1 as an error. Its
exception indicator stays clear. [The two-argument proof](../examples/parse_scalars/Callbacks.v)
uses a truth callback that changes what the second argument's index
method reads. Starting at 11, it stores the new number if it fits and
leaves the second cell alone on overflow. Both paths store 1 in the first
cell. [The trace proof](../theories/Runtime/ScalarOrder.v) establishes
both directions of this characterization. [Native tests](../examples/parse_scalars/check_parse_scalars.py)
exercise both orders of failure, the limits of the integer conversions,
all 256 byte values and reentrant state changes.

## Borrowed string parameters

The [string rules](../theories/Runtime/ParseStrings.v) model six more
flat units from [getargs.c](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L839-L958).
The count is a byte count. UTF-8 encoding can fail, including for an
isolated surrogate. The nullable forms accept Python `None` and write
a null pointer, plus a zero count when present.

| Units | Accepted storage | Embedded zero |
| --- | --- | --- |
| `s`, `z` | Unicode UTF-8 cache | Rejected before writing the pointer |
| `s#`, `z#` | UTF-8 cache or a qualifying buffer | Included in the count |
| `y` | Qualifying buffer | Rejected after writing the pointer |
| `y#` | Qualifying buffer | Included in the count |

[CPython's helper](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L1212-L1248)
clears the pointer before checking for a release slot on the original
argument. A bytearray or a memoryview can therefore give the caller a
null pointer with the old count still intact. A qualifying exporter must
provide a simple buffer. Its returned view may name a different owner.

[The Iris proof of borrowing](../theories/Iris/ParseStrings.v) composes
acquisition, projection and release. It consumes the temporary ticket.
The uncounted `y` branch then calls `strlen`. Its precondition requires
a readable terminated string in every state that can reach that scan.
Earlier conversions and release callbacks can change that state.
The [Caesium binding](../theories/CAPI/ParseStrings.v) records the
address written into caller storage. Dereferencing it later needs
separate evidence that the corresponding bytes remain readable.
The binary wrappers match the pinned `va_arg` type `char **` and treat
the returned bytes as read-only.

[One client](../examples/parse_strings/Proof.v) reads the stack count
only after a successful call. Another passes the same string containing
a zero twice to `s#s`. The first two writes survive the second conversion's
failure. [Binary clients](../examples/parse_binary/Proof.v) distinguish
the pointer written before an embedded-zero error from the null pointer
written on a rejected export. [Text tests](../examples/parse_strings/check_parse_strings.py)
and [binary tests](../examples/parse_binary/check_parse_binary.py) inspect
the actual addresses and untouched words on both paths.

## Active buffer views

The [view rules](../theories/Runtime/ParseViews.v) use the same tuple
check and cleanup algorithm as `O&`. All four successful units register
a cleanup. The resources left in each descriptor depend on the path.

| Unit and input | On success | During release |
| --- | --- | --- |
| `y*` or non-text `s*` | A simple export | Invoke the returned provider's hook when present, then release its reference |
| `w*` | A writable export | As above |
| `s*` or `z*` on Unicode | A read-only view of the UTF-8 cache | Check for a release hook on the string's current class and release the root |
| `z*` on Python `None` | A null owner and base, size zero | Leave the world unchanged |

For other non-null inputs, `z*` follows `s*`. [The Iris proof](../theories/Iris/ParseViews.v)
uses the existing export and release contracts. A redirected export
owns a ticket for the returned provider. The two `PyBuffer_FillInfo`
paths use separate initialization contracts.
[The Caesium proof](../theories/CAPI/ParseViewFill.v) derives both from
one fill API given a null base, a canonical receiver address and a UTF-8
size that fits in `Py_ssize_t`. A failed conversion leaves
storage available to the caller, with no permission to release that
failed descriptor. An earlier registered export has already been released
and its owner field is null. The caller must release each view retained
on success, even when several came from the same exporter.

A failed [writable request](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L1174-L1197)
clears the exporter's error before the parser reports its own. Both
actions can affect the runtime. [The rollback theorem](../theories/Runtime/ViewRollback.v)
characterizes `s*y*w*` when two simple requests succeed and the writable
request fails. It records the two provider releases in their actual order
and threads the replacement exception through both. It allows arbitrary
tickets, reentrant callbacks and separate worlds at each step.

[The generated clients](../examples/parse_views/Proof.v) prove this
rollback, a successful `z*w*` on `None` and a writable exporter, and a
`y*` client that reads the length before releasing the descriptor.
The last result is exactly the existing acquire, measure and release
relation. [The wrappers](../examples/parse_views/parse_views.c) use
`Py_buffer *` slots and explicitly cast to the types retrieved by
the pinned [`y` branch](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L839-L853)
and `w` branch. [The pointer proof](../theories/CAPI/PointerCasts.v)
accounts for these casts in the generated functions.

[Native tests](../examples/parse_views/check_parse_views.py) verify
release order via Python callbacks and check that a bytearray stays
pinned until the last of three views is released. They also exercise
the different `y*` and `w*` diagnostics for the same raising exporter.

### Resizing an exported bytearray

[A second client](../examples/parse_resize/parse_resize.c) parses `y*`
into a local descriptor, calls `PyByteArray_Resize(target, 0)`, then
releases its view before returning the status. On a parse error it
skips both calls. [The proof](../examples/parse_resize/Proof.v) requires
evidence that the view belongs to the target bytearray. In general a
buffer provider can redirect a request.

The [Iris rule](../theories/Iris/ByteArrayExports.v) checks the
descriptor's live ticket against the export table. The [binding](../theories/CAPI/ExportResize.v)
uses the existing resize contract and preserves the ticket for release.
For a known successful acquisition, `wp_direct` derives the result.

| Target at acquisition | Resize result | State at release |
| --- | --- | --- |
| Empty | 0 | Unchanged, clear indicator |
| Nonempty | −1 | Same bytes, active-export error pending |

[The trace](../theories/Runtime/ExportResize.v) distinguishes this state
from the state after release. A release callback may mutate the object.
The proof allows additional views to stay open.
[Native tests](../examples/parse_resize/check_parse_resize.py) exercise
an extra live view and a separate equal-content target that can resize.

## Encoded copies

The [encoding model](../theories/Runtime/ParseEncoded.v) covers `es`,
`et`, `es#` and `et#` from the
[pinned parser](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L951-L1114).
All four encode Unicode. A null encoding name selects UTF-8. For bytes
and bytearrays `et` and `et#` retain the input and copy its storage
directly. These paths can succeed even with an unknown encoding name.
The model uses the existing codec relation for Unicode, so an encoder
may change the world before the next tuple item is inspected.

| Form | Initial pointer | Copy and ownership |
| --- | --- | --- |
| `es`, `et` | Ignored | Reject embedded zeros, otherwise allocate and copy the terminated data |
| `es#`, `et#` | Null | Allocate and copy, including any internal zeros |
| `es#`, `et#` | Caller storage | Check the supplied capacity and copy in place, preserving the suffix |

The count on success excludes the trailing zero. A capacity equal to
that count is one byte short. The profile requires nonnegative
capacities within the caller's writable storage and a temporary whose
length plus one fits in the model's signed size bound. It assumes
distinct writable slots and access to the source bytes through the
copy. Allocator actions are separate from changes to the Python heap.

[The Iris proof](../theories/Iris/ParseEncoded.v) composes the source,
copy, temporary release, error and cleanup contracts. A failed
allocation writes null. The parser releases the temporary before
reporting the allocation failure. Successful allocation transfers a
Mem-domain block to the caller or registers it for cleanup if a later
unit fails. A caller-supplied block never enters the cleanup queue.

[The pair theorem](../theories/Runtime/EncodedPair.v) gives both
directions of the failure trace for a raw input followed by an invalid
one. [The Caesium binding](../theories/CAPI/ParseEncoded.v) distinguishes
a failed allocation, a short caller buffer and a later rejection. In
the last case a parser-owned pointer has been cleared, but the count
survives. A caller-owned copy survives with its count and the bytes
beyond the terminator intact.

[The C proofs](../examples/parse_encoded/Proof.v) verify a two-local
client that initializes the pointer, parses, calls `PyMem_Free` on
success and returns the count. The failure path leaves the count
unread. Another generated client frees and clears a pointer, discharging
the shared cleanup obligation. These results assume the individual
parser and memory contracts. They do not verify the body of
`Python/getargs.c`.

[Native tests](../examples/parse_encoded/check_parse_encoded.py) cover
raw byte subclasses, capacities on both sides of the boundary and a
codec that mutates the next input. A separate [CPython allocator
probe](../examples/parse_encoded/probe.c) fails the first or second
allocation, observes the original pointer at free time and checks the
surviving count. It wraps the allocator only in an isolated interpreter.

## Mixed formats

[The mixed parser](../theories/Runtime/ParseChoice.v) makes a choice
at each format unit. One tuple check supplies all the inputs, using
the left model's tuple rules. The two models share the runtime world
and exception type. Both directions of `conversion_embedding` relate
an unmixed scan to the original conversion, including partial writes
and the world after cleanup.

[The Iris rule](../theories/Iris/ParseChoice.v) combines two unit
contracts. Each unit keeps its own output resource and, when needed,
a proof that the parser can release it. A single queue preserves the
order across families. [The C binding](../theories/CAPI/ParseChoice.v)
counts actual pointers separately from input objects. For example,
`et#s*p` has three inputs and five variadic arguments. The binding
checks the signature of each unit as well as the total count.

In [the generated client](../examples/parse_mixed/parse_mixed.c),
`client_pinned_truth` parses `s*p` and returns a C integer. When the
first object takes the buffer-export path, [the trace](../theories/Runtime/ParsePinned.v)
and [the Caesium proof](../examples/parse_mixed/Proof.v) give three cases.

| Outcome | Who releases the view | Result |
| --- | --- | --- |
| Acquisition raises | No successful view | −1 with that error, no truth call |
| Truth test raises | Parser cleanup | −1 with the truth error pending |
| Truth test returns | Client after reading the parse status | 0 or 1 with no pending error |

The truth test runs in the state after acquisition. Release uses the
current slot of the provider recorded in the descriptor. A provider
may differ from the object passed to the parser. The proof needs the
parser and release contracts and allows both callbacks to change state.
It leaves the failure descriptor available for reuse.

[The native tests](../examples/parse_mixed/check_parse_mixed.py) change
a byte through an alias during `__bool__` and try to grow the array.
A Python provider observes the changed byte during release. Further
cases check that a failed `O!` skips the callbacks and that a failed
truth test preserves a caller-owned `et#` copy. The generated wrappers
for these longer formats forward the mixed contract.

[The callback refinement](../theories/Runtime/ParseResize.v) specializes
this example to a known bytearray export and a callback that writes an
in-bounds byte, then attempts to grow the same array. The write preserves
the ticket and extent. The proof rules out successful growth using the
export table and the resize contract. It assumes the acquisition and
callback behavior, including the connection to that table.
[The generated client theorem](../examples/parse_mixed/Resize.v) then
covers both ways out. Propagation releases the view with the resize
error pending and returns −1. A handler can clear that error and
return a Boolean, in which case release runs with a clear indicator.

### Safety after an earlier callback

[`safe_scan`](../theories/Runtime/ParseUnits.v) requires each unit's
precondition in every state in which the parser reaches it. For a
successful prefix this includes every possible callback result.
A failure or an absent optional argument ends the obligation.
[`implement_tuple_for`](../theories/Iris/ParseUnits.v) and
[`implement_choice_for`](../theories/Iris/ParseChoice.v) derive a
parser contract from unit contracts with these preconditions.
A family that works on all inputs can use `restrict_visit`.

[`prepend`](../theories/Runtime/ParsePrefix.v) removes a leading
unit with no cleanup, such as a truth test, from the rest of the
proof. The suffix runs in the updated world, with the same outcomes
and cleanup behavior as a parser for that suffix alone. The first
write survives a later error.

For `py`, [the admission theorem](../theories/Runtime/ParseScan.v)
reduces the requirement to a readable terminator after every successful
truth test and subsequent successful borrow. The corresponding `py#`
has no scan requirement. [The C proof](../examples/parse_scan/Proof.v)
derives the final pointer and integer from the state after those
callbacks, with no hypothesis about the initial bytes. If the first
zero is at the reported length, the result is the truth value. If it
is earlier, the client returns −1 with an error and the pointer
remains written. A failed truth test leaves the pointer untouched.

[The native test](../examples/parse_scan/check_parse_scan.py) uses
three exported bytes with a fourth byte reserved for termination,
and a truth callback that inserts or removes a zero in the middle.
A counted test also passes exactly three bytes with no terminator.

[The Iris unit proof](../theories/Iris/ParseBinary.v) derives the
`y` and `y#` contracts from separate operations. It clears the output
before checking for a release method, then acquires a temporary view.
[`implement_into`](../theories/Iris/ParseStrings.v) publishes the
pointer before giving the view back. The descriptor's storage is
available for reuse on every return. The counted path writes the
saved length. The uncounted path obtains permission to run the scan
from the per-unit precondition. This derivation assumes primitive
bindings for the loads, stores, buffer operations and error creation.
