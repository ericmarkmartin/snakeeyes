# Positional object arguments on a graph

The [positional parser](parse-args.md) specifies what each output
word contains. The graph implementation also tracks whether the caller
can still use that word after releasing the argument tuple.

## Reading and publishing

* [ObjectFormat](../theories/Runtime/ObjectFormat.v) decodes the bytes
  of positional `O` formats. A leading `|` makes every unit optional.
  The decoder stops at `:` or `;`, so the diagnostic suffix may itself
  contain `O` and `|`. The `read_exact` and `unambiguous` theorems
  characterize the accepted patterns in both directions.
* [GraphArguments](../theories/Runtime/GraphArguments.v) reads the
  tuple payload directly, including on a subclass. For `PyArg_Parse`
  the single input is the object itself. For `PyArg_ParseTuple` and
  `PyArg_VaParse` the elements are the arguments. `PyArg_UnpackTuple`
  accepts explicit bounds. The preflight checks precede writes.
* [ArgumentSlots](../theories/Iris/ArgumentSlots.v) walks the write
  list using a primitive store contract. Each destination has its
  own exclusive resource. If the parser stops after one of two outputs,
  the second retains its previous bytes. The [C proof](../theories/CAPI/ArgumentSlots.v)
  identifies this operation with `ParseArgs.apply_writes`, including
  untouched words that have no pointer interpretation.
* [The implementation](../theories/Iris/GraphArguments.v) composes an
  authoritative graph read, the write loop and exception installation.
  In this profile, two reserved roots supply instances for system and
  type errors. Installing one acquires another root for the indicator.
  Successful writes create no roots. The ordinary API contracts hide
  the exact multiset tracked by `run_counted`.
* [ArgumentCursor](../theories/Iris/ArgumentCursor.v) obtains the
  output list from the active cursor, runs the direct parser on a
  private snapshot, and preserves the original cursor on every return.
  The native observer reads both arguments after `PyArg_VaParse`.

## Retaining a result

The generated [C clients](../examples/parse_args/parse_args.c) use the
same successful tail. They load the output and call `Py_XNewRef`.
`client_hold` requires one object and leaves its local uninitialized
before parsing. `client_optional_or_self` initializes the local with
its input tuple. With `|O`, the latter accepts an empty tuple and
promotes the unchanged local. A supplied Python `None` overwrites the
local with the address of the actual object.

| Input to the optional client | After dropping the caller's tuple reference |
| --- | --- |
| Empty tuple | The returned root keeps the tuple alive. |
| One element | The returned root keeps that element alive. |
| More than one element | The type error is pending. No output is loaded. |
| Non-tuple | The system error is pending. No output is loaded. |

[ArgumentHold](../theories/Iris/ArgumentHold.v) executes initialization,
parsing, conditional promotion and a separate caller drop. The empty
case acquires a second root to the same identity before either root is
released. [ArgumentExample](../theories/Iris/ArgumentExample.v) starts
with a fresh graph, runs those steps and performs a tracing sweep.
Its examples establish exactly which identities remain live and which
are retired.

[ArgumentBorrow](../theories/Iris/ArgumentBorrow.v) takes the case of a
tuple containing the same object twice. Two distinct destinations get
the same borrowed address. After dropping the tuple and collecting,
both words remain intact, but neither supplies a valid borrow of the
retired identity. The [native tests](../examples/parse_args/check_parse_args.py)
use weak references to observe collection without dereferencing either
word. A tuple subclass raises if iteration, indexing or length dispatch
is attempted.

## Physical output cells

The [shared graph worker](../theories/Iris/GraphArguments.v)
`counted_words` admits either logical cursor cells or caller-owned C
storage. It reads the tuple from the authoritative graph, computes
the destination updates, walks the cells and installs an exception on
failure. The root count stays unchanged for borrowed outputs.

[The C store proof](../theories/CAPI/ArgumentWord.v) discharges a
single write request using a pointer assignment. `wps_prefix` repeats
the argument for a whole write list, including skipped slots. The
caller supplies exclusive storage with pointer layout. Old contents
may be uninitialized or stale. The proof never reads through them.

The [entry links](../theories/CAPI/PositionLink.v) connect the spelling,
argument handle, output locations and integer result of a Caesium call
to this worker. One link handles direct argument lists and copied
cursors. A second accepts the explicit bounds of `PyArg_UnpackTuple`.
The [linked clients](../examples/parse_args/Linked.v) derive both the
parser and promotion contracts from those links. `wp_load` determines
the exact returned pointer and the indicator, including the optional
case in which the tuple itself is returned with a fresh root.

## Exact root counts for C clients

[PositionCount](../theories/CAPI/PositionCount.v) starts from the
same parser and promotion links, retaining the exact base multiset of
roots. The parser writes a borrowed pointer without changing the base.
On a failed parse the indicator holds the error separately. On success
the subsequent promotion adds exactly one occurrence of the selected
object, even if another argument already owns it.

[Counted](../examples/parse_args/Counted.v) applies these rules to
both generated selection clients. The shared control-flow proof reads
the output only on success. The counted postcondition can also carry
the builder's sequence table and cache through parsing, as required
for [eager retirement](build-parse.md) of a fresh temporary.

[PositionReport](../theories/CAPI/PositionReport.v) specializes the
worker to caller-owned C cells. `tuple_outputs` records the exact
status, indicator and remaining root multiset on all branches. On
success, each supplied argument is live in the current graph and
the remaining words keep their old contents. A wrong count or a
non-tuple keeps every word unchanged. These conclusions use the
object-only positional profile. A format that performs conversions
and callbacks can fail after storing earlier outputs.

The [generated output wrappers](../examples/parse_args/Outputs.v)
share these rules for direct calls, cursor calls and explicit
unpacking. `wp_unpack_optional` proves that unpacking one object into
a pair preserves the second word even if it already contains the
same address. `wp_oversized` proves that rejecting more than two
arguments preserves both words. Neither call changes the base
multiset. The native checks also exercise a maximum smaller than
the number of supplied output addresses.

## Dropping the source of borrowed outputs

The generated `client_read_and_drop` consumes one reference to
its argument tuple. It calls `client_pair`, saves the integer result,
drops the tuple and returns the saved integer. The [stack rule](../theories/CAPI/StatusRelease.v)
proves that this release happens on both branches. The wrapper
never loads an output word.

[ReadAndDrop](../examples/parse_args/ReadAndDrop.v) proves the exact
remaining roots and indicator, first with deferred collection and
then after a [graph sweep](../theories/Iris/CountedSweep.v). The
sweep requires full metadata for every record. Its roots include
the pending indicator independently of the argument reference.
The proof assumes release removes one root and has no other effects.
It concerns this graph policy. Finalizer callbacks require a
separate release proof.

[RetiredOutputs](../examples/parse_args/RetiredOutputs.v) checks
the single, repeated, empty and wrong-type cases for `OO` and
`O|O`. If the input supplies the only path to a child, the sweep
retires that child even when the parser wrote its representation
twice. The postcondition preserves the bytes in the two caller-owned
cells. It grants no permission to compare, promote or dereference
a retired pointer. The native fixture makes a fresh tuple, records
the child’s representation while live and checks only byte copies
of the destinations after release. A weak reference independently
observes that the child has gone away.

## Keeping only the first output

The basic `wp_keep_first` rule for `client_keep_first` accepts
`OO` or `O|O`, optionally with a diagnostic suffix. It assumes an
arbitrary previous word and requires a mandatory first slot. The client promotes exactly one object, releases the tuple
and returns the new reference. On failure it releases the tuple
without reading either word or invoking promotion.

The [runtime relation](../theories/Runtime/RequiredObject.v)
proves that a required first word comes from the actual tuple. The
[Iris continuation](../theories/Iris/RequiredObject.v) shares the
load, promotion and release proof across two bindings. It counts
the new root before consuming the owned input reference. Both identities
may coincide. The [logical worker](../theories/Iris/RequiredHandle.v)
implements the protocol using handle cells and the object graph.
The [C binding](../theories/CAPI/RequiredObject.v) uses a physical
load and separate foreign links. The [generated client proof](../examples/parse_args/KeepFirst.v)
combines the two generated functions and specializes the foreign
promotion obligation to the successful path.

[RequiredSample](../theories/Iris/RequiredSample.v) and
[SavedOutputs](../examples/parse_args/SavedOutputs.v) check the same
cases with and without a C ABI. In a repeated pair both output
words name the same item and the client acquires one root for it.
In a distinct pair the second item can be collected immediately
unless it is reachable through the first. The linked example retains
the attribute `peer` and its target. Dropping the last returned root
then retires both objects. The native test checks these lifetimes
using weak references and reads the output cells only as bytes
after release.

### An optional first slot

[FirstSlot](../theories/Runtime/FirstSlot.v) proves the exact condition
under which a caller may ignore the previous first word. The format
must require an argument or the input must be known to differ from
the empty tuple. This includes wrong-type and oversized
inputs, since the error branch skips the load. For an empty tuple
and `|OO`, parsing succeeds without performing a write.

The more general `wp_keep_slot` accepts an initialized first cell
borrowing a live non-null object whenever a successful omission is
possible. The [optional client rules](../examples/parse_args/OptionalOutputs.v)
distinguish three consequences.

- When a nonempty tuple supplies the first word, the previous bytes
  may be arbitrary.
- A separately owned fallback keeps its old reference and receives
  a new one.
- If the tuple itself is the fallback, its single incoming reference
  suffices. The returned reference replaces it before the input is
  released.

The [logical example](../theories/Iris/OptionalSample.v) and
`wp_self_sweep` use the same graph. The tuple survives while an
object named only by the ignored second word is collected. The
native test checks that the second word does not keep its previous
object alive.

### Storing the fallback in the verified client

`client_keep_or_self` first writes `*first = args`. It then hands the
owned argument to `client_keep_first`. The [store rule](../theories/CAPI/InitializeOutput.v)
checks the loads, assignment and subsequent call in the generated body.
The [client proof](../examples/parse_args/UseDefault.v) requires only
writable storage for the first destination, even if the parser can
omit that argument.

For `|OO`, [agreement_iff](../theories/Runtime/DefaultOutput.v) compares
this result with the one-output `|O` selector. On a pair the wider
selector returns the first item and the narrower one raises. On every
other input their results agree. Their ownership requirements differ
because this client consumes the argument.

On rejection, the initial store remains visible and the second cell
stays untouched. No result is promoted. The [logical witness](../theories/Iris/DefaultWitness.v)
and `wp_rejection` show a wrong-type input being collected while its
representation remains in the first cell. The native test records
the expected bytes while the object is live and compares byte sequences
after release.

### NULL as an initialized fallback

`client_keep_first` also accepts an initialized null fallback.
`Py_XNewRef(NULL)` then returns `NULL` without raising. A supplied
Python `None` has a non-null address and receives a reference like
any other object.

[null_without_exception](../theories/Runtime/NullOutput.v) proves
that a null result with a clear indicator occurs exactly when the
first optional slot is omitted. The [logical rule](../theories/Iris/NullOutput.v)
and [C rule](../examples/parse_args/NullableOutputs.v) require a null
first word only on that path. The C proof compares decoded locations
and does not assume a unique byte representation of a null pointer.

With the same empty input and a null first slot, `|OO` and `O|O`
produce identical output bytes and both return `NULL`. Only the former
calls the promotion service. After the input is released,
`wp_empty_sweep` and the [logical witness](../theories/Iris/NullSample.v)
retire the same two objects. The failed parse retains an extra root
for the pending exception. The native test uses a pointer return type
so Python can distinguish a clear indicator from a propagated exception.

## Turning an optional result into a status

[client_first_status](../examples/parse_args/parse_args.c) consumes
its input and any promoted first item. It calls `PyErr_Occurred` only
when the result is null. The [C proof](../examples/parse_args/Classify.v)
and [logical client](../theories/Iris/StatusSample.v) establish the
same three branches.

| Parser outcome | Promotion | Indicator probe | Status | Pending error |
| --- | --- | --- | --- | --- |
| Supplied first object | Yes | No | 1 | None |
| Omitted first object with null fallback | Yes | Yes | 0 | None |
| Rejected input | No | Yes | −1 | Preserved |

The [reusable Iris rule](../theories/Iris/OptionalStatus.v) takes a
release relation so that a finalizer can change the world on the
successful branch. Its [Caesium specialization](../theories/CAPI/OptionalStatus.v)
accepts a typed argument list and one pointer local. The
[counted probe](../theories/Iris/CountedProbe.v) borrows the current
exception class and restores the same indicator and root multiset.

The [graph cases](../examples/parse_args/Classes.v) check precisely
which services the client needs for each input. After the final release
and sweep, the returned item and its peer can both be collected,
including when the first item held the only link to its peer.
The status and pending indicator stay available. A native test records
the returned integer before ctypes propagates the exception and checks
that the input is released before the last reference to the item.

## Scope

The graph implementation realizes the public Iris interfaces for the
positional object profile. Its diagnostic instances have fixed identity
and it assumes a closed graph with fully initialized tuple payloads.
It imposes no physical representation for addresses or variadic tails.
The eight-unit bound for format parsing comes from the pinned
`Python/getargs.c` cleanup storage. Explicit unpacking uses the supplied
ordered count bounds.

The [Caesium proofs](../examples/parse_args/Proof.v) use the public
parser and promotion contracts. The [specializations](../examples/parse_args/Graph.v)
derive precise output prefixes, optional aliasing and the result of
each generated call for the graph model. These proofs leave the
physical implementation of CPython's parser and its `va_copy` as
separate obligations.
