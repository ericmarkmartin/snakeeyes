# Filesystem path conversion

`PyOS_FSPath` accepts a string or bytes object directly, including subclasses,
and returns a new reference to the same object. This path does not inspect
`__fspath__`. For other objects the runtime model separates special-method
lookup from the method call. Either can run Python code. CPython 3.13.15
replaces lookup failures with a type error but propagates exceptions from
the call. The model includes release of the bound method and any ill-typed
return value.

The two argument converters both start with this resolution. A matching
representation passes through unchanged. `PyUnicode_FSConverter` encodes
text to bytes. `PyUnicode_FSDecoder` decodes bytes to text. The model uses
the existing filesystem codec operations. A runtime that establishes
`utf8_escape` can additionally reason about UTF-8 with the built-in
`surrogateescape` policy. Other platform or handler choices remain abstract.

Both converters check the complete output for embedded zeros before
publishing a strong reference. Their return values follow the converter
protocol in `Include/modsupport.h`.

| First argument | Return code | Effect on the caller's pointer slot |
| --- | --- | --- |
| Object, success | `Py_CLEANUP_SUPPORTED` | Install a new reference to a zero-free path. |
| Object, exception | `0` | Preserve the old bytes, which may be uninitialized. |
| C null, cleanup | `1` | Consume the existing reference, release it and clear the slot. Preserve the pending exception. |

The output slot must be writable, and the caller must account separately
for any prior reference it held. Passing Python's `None` invokes conversion
and may raise. A C null first argument is valid only for cleanup.

`examples/path_conversion` verifies two uses of a local slot.
`wp_check_path` calls cleanup only on the successful branch and proves that
the accepted bytes contained no NUL. `wp_decode_path` transfers the decoded
reference to its caller or returns null on failure. The native checks
exercise special-method dispatch, errors, reference counts and the exact
slot contents after failure and cleanup.

## Implementing the path and converter contracts

[PathDispatch](../theories/Runtime/PathDispatch.v) decomposes resolution
into a representation test, optional method lookup, invocation and
result validation. The [Iris implementation](../theories/Iris/PathDispatch.v)
takes five services. It acquires a separate root for a direct string
result. On the method path it drops the captured callable before
validating the result, even when the method raised. If the result has
the wrong type, the diagnostic runs before release of that result.
`publish_resolve` exports the existing path contract through a caller
loan and a publication service, so handles can differ from object IDs.

[PathEncoding](../theories/Iris/PathEncoding.v) composes resolution
with both conversion directions. The [codec premise](../theories/Runtime/PathEncoding.v)
requires a successful result to have the requested representation and
retain its contents through release of the input. The zero check then
reads that output. The models can use different codecs and error
handlers in different worlds.

[PathSlot](../theories/Iris/PathSlot.v) specifies the order of access to
the caller's slot. It installs a strong reference only after a successful
check and returns the original slot on failure. Cleanup reads the
destination, gives the release service its reference with the pointer
still in the slot, then clears the slot. A reentering service may
observe the pointer and must restore the same pointer before returning.
[PathCell](../theories/Iris/PathCell.v) supplies an implementation using
exclusive logical cells and an independent root. The logical cells
describe initialized pointer values. The abstract rule and C binding
also allow initially uninitialized bytes.

In CPython 3.13.15, `Objects/unicodeobject.c` uses this release-before-clear
order in both `PyUnicode_FSConverter` and `PyUnicode_FSDecoder`. The
[native regression](../examples/path_conversion/check_path_conversion.py)
returns a temporary string or bytes subclass. Its finalizer compares
its numeric identity to the slot while cleanup runs. The slot is null
afterward. The test never reads an object through that pointer.

## A descriptor that replaces itself

[PathLookup](../theories/Runtime/PathLookup.v) uses special-method lookup
on the type. In the [example graph](../theories/Runtime/PathGraph.v),
the receiver has a shadowing instance attribute. Its class initially
inherits a descriptor from the parent. During binding that descriptor
installs a new method on the child. The current call uses the target
returned by the getter. A second call uses the new class member. The
instance attribute takes priority on neither call.

[PathCases](../theories/Runtime/PathCases.v) gives exact results and
ordered events for ten configurations and both conversion directions.
A getter failure becomes a type error. A body failure propagates even
while the captured target is released. An invalid result is released
after the type error is set. Strings and bytes with embedded zeros can
pass resolution, then fail conversion. The finite codec profile includes
the U+DCFF and FF round trip and an unencodable high surrogate. Other
encodings remain parameters of the general contract.

[The graph implementation](../theories/Iris/PathGraph.v) couples these
effects to authoritative storage, method roots and an exception root.
[The Iris examples](../theories/Iris/PathCases.v) allocate a fresh graph.
`distinct_paths` retains both outputs through the second call.
`converted_scene` runs the converter on an exclusive logical cell and
executes cleanup on success. Release events mean that a reference was
dropped. The graph reserves these identities, and an exception traceback
can keep a Python callable alive after the API drops its reference.

[Callbacks](../examples/path_conversion/Callbacks.v) specializes the
generated C clients to the same graph transitions under the C API
contracts. `wp_two_calls` keeps the first path while the second lookup
runs. `wp_check` includes the final release in its success state and
`wp_decode` gives the decoded reference to its caller. These proofs
assume that the C entries implement their contracts. The graph realization
covers the logical operations and does not verify CPython's C bodies.
The native suite runs the replacement case through all three clients.

## Using the same receiver in two converter positions

The [tuple example](../theories/Runtime/PathSchedule.v) passes a single
object twice. Its first conversion to bytes binds the original method.
The next conversion to text calls the replacement installed by that
getter. An optional third argument can force rollback. In that case
there are three distinct releases with the value error pending.

1. The decoder refuses the string containing a zero and drops its
   temporary. Its destination still holds the old value.
2. The parser calls the first converter with a null input. It drops
   the bytes reference and clears the first destination.
3. The parser calls the second converter with a null input. It drops
   the text reference and clears the second destination.

The parser preserves the class mutation. In
[the Iris retry proof](../theories/Iris/PathSchedule.v), taking the
raised exception transfers its root to the caller before the next path
lookup. That lookup sees the new method. The successful two-argument
case instead transfers both strong references and preserves the third
slot. The cases also cover too few arguments and a non-tuple input,
both of which fail before any converter runs.

[UnitProgram](../theories/Runtime/UnitProgram.v) proves that deterministic
unit handlers and diagnostics compute the exact relational parse result.
The [Iris interpreter](../theories/Iris/UnitProgram.v) also permits
nondeterministic services. Its rollback rule is shared with the keyword
interpreter. [ConverterFormat](../theories/Runtime/ConverterFormat.v)
recovers the required count from the actual flat `O&` bytes, including
optional units and diagnostic suffixes.

[PathTuple](../theories/Iris/PathTuple.v) reads the tuple from the graph.
Its internal argument representation carries a root per occurrence,
including two separate loans when the same receiver appears twice.
It uses the path converters and the same cells as standalone conversion.
[The generated client](../examples/parse_converters/Callbacks.v) uses
the C parser contract and the two C converter contracts. The
[native checks](../examples/parse_converters/check_parse_converters.py)
exercise all fifty combinations of tuple shape and lookup behavior.
In the rollback case, two subclass finalizers record all three
addresses before and after the first destination is cleared.

### Lending the tuple without lending its children

[PathLoans](../theories/Iris/PathLoans.v) gives the public caller a
simpler contract. `parser_ok` requires one reference to the tuple.
[GraphPins](../theories/Iris/GraphPins.v) temporarily acquires one root
per tuple position from its verified immutable edges. The graph
multiset counts duplicate occurrences independently. The closing rule
removes the temporary roots on both success and failure, preserving
the returned references and pending indicator. `realize_public`
bootstraps just the receiver root. `retry` takes the exception and
opens a fresh loan to invoke the replacement through that same tuple.

[TupleLoans](../theories/Iris/TupleLoans.v) adapts all converter
destinations and restores their public contracts for each resulting
slot state. [BindingScope](../theories/Iris/BindingScope.v) permits the
ghost updates on both sides of a call. The
[Caesium equivalences](../theories/CAPI/BindingScope.v) show that both
updates can be absorbed by the existing WP. This also works with
projected results and newly owned references.

The [C specialization](../theories/CAPI/PathLoans.v) therefore uses
the same entry point for the internal and public contracts.
`wp_direct` in [Callbacks](../examples/parse_converters/Callbacks.v)
requires only a tuple reference from the C caller and returns it with
the value error and final destination contents. Both the logical
implementation and generated client use the same
[triple-call reduction](../theories/Iris/PathScenario.v). The temporary
loans are logical accounting and do not assert that CPython increments
every argument's physical reference count.

### Reading the cells during rollback

[CleanupTrace](../theories/Runtime/CleanupTrace.v) records the state
between release and clearing at each registered position. Projection
onto the final world recovers the original cleanup relation.
[PathWatch](../theories/Runtime/PathWatch.v) computes the snapshots
for the repeated receiver. Let `a` and `b` be the two valid path
addresses and `old` the third slot's original contents.

| Point in the failed parse | First slot | Second slot | Third slot |
| --- | --- | --- | --- |
| During the first release | `a` | `b` | `old` |
| During the second release | null | `b` | `old` |
| On return | null | null | `old` |

[CellSample](../theories/Iris/CellSample.v) borrows the exclusive cells
and the exception state to append each observation. A pointer value
in the log grants no reference to its target.
[PathUnwind](../theories/Iris/PathUnwind.v) handles arbitrary registered
positions. The observer leaves the conversion calls unchanged.
[PathObserved](../theories/Iris/PathObserved.v) runs the instrumented
parser from one fresh tuple root. `recorded_cleanup` proves both samples
with the original value error pending, along with the final cell values.
The graph observer runs on every registered release. In CPython only
a release that runs the relevant finalizer produces a Python observation.
The native regression uses two temporary subclasses on the direct bytes
path and compares their numeric addresses, without dereferencing them.
