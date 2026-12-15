# Runtime objects and Iris contracts

SnakeEyes separates the pure effect of an operation, the logical resources
that move across a call, and the machine code implementing it. The modules
under [theories/Iris](../theories/Iris) import Iris and the pure runtime.
They have no dependency on Caesium.

## What keeps an object alive?

[Runtime/Objects.v](../theories/Runtime/Objects.v) models one interpreter as
a finite map from logical identities to object records. A missing key is
available for allocation. A retired identity keeps a tombstone. This lets
an implementation move an object or reuse an address while a proof still
distinguishes the old identity.

A record has a class, attributes, other strong edges and an optional view
of tuple items or class bases. An ordinary object can carry extra edges,
such as references captured by a closure. A closed heap has a live target
for each strong edge. Class and base links additionally point to classes.
These conditions allow self-references, including a metaclass that is its
own class. They leave method selection and the MRO to separate relations.

[Iris/Ownership.v](../theories/Iris/Ownership.v) combines an authoritative
ghost map with an authoritative multiset of logical roots. The interpreter
holds `object_store γ h roots`. A proof may additionally hold any of the
following resources.

| Resource | What it guarantees alongside the store |
| --- | --- |
| `root γ x` | The object is live. Its contents may change. |
| `object_fact γ x q d` | The record is exactly `d`. Read fractions agree. Updating a record takes the full share. |
| `retired γ x` | The ID has been retired. This fact is persistent and incompatible with a root for that ID. |

Two roots for the same object are independent obligations. The
`aliases_count` lemma proves a lower bound of two in the logical multiset.
The multiset makes no claim about physical reference counts or how the
collector finds roots. Releasing a root leaves the object graph unchanged.
The `object_retire` rule is sufficient for reclaiming one object after its
roots and incoming edges from other objects are gone. It requires the
full record share.

[Group retirement](../theories/Iris/Collection.v) permits a closed set of
unrooted objects to retire together. Incoming edges from surviving objects
must be absent. Internal cycles and edges to surviving objects are allowed.
`Cycle.collect_cycle` constructs a pair that can only retire together. The
[graph proofs](../theories/Runtime/Collection.v) show that every path from
a root is preserved. [Tracing](tracing.md) computes the live set,
proves the sweep is idempotent, and protects queued weak callbacks
through later collections.

For example, `root_tuple_item` turns a valid tuple index and a fractional
tuple fact into a new root for the selected element. The proof uses closure
of the graph. In `retain_item_retire_tuple`, that root survives retirement
of the unrooted tuple, even if its edge was the only way to reach the
element before the lookup. A bare index or old address provides no such
guarantee.

[Iris/Allocation.v](../theories/Iris/Allocation.v) discharges these
conditions for a fresh temporary tuple. Its `bootstrap_tuple_lookup`
example starts with no resources and builds a metaclass, a base class, a
tuple class and an instance. It roots the instance, looks it up in a fresh
tuple, then retires the tuple. The proof ends with two independent roots
for the live instance and a tombstone for the tuple.

## Calls and callbacks

[Iris/Contract.v](../theories/Iris/Contract.v) defines a `binding` for one
entry point. It supplies a call rule `run` with a postcondition and proves
the Iris consequence rule `run_wand`. The unary contract transfers a receiver
and a runtime with a clear exception indicator to the callee. The caller
receives the receiver back, the runtime at the resulting world and evidence
of the pure operation relation. `Raised e` sets the indicator to `Some e`.
`Returned x` clears it.

A callback can mutate the world and make nested calls. The
`implement_dispatch` theorem combines a proof that the wrapper forwards
to its selected handler with proofs about the handlers. Each handler need
only satisfy its contract for receivers that actually select it. The
missing-handler branch proves the specified exception effect. A binding
still needs to justify how the wrapper performs the call.

[Iris/Reference.v](../theories/Iris/Reference.v) defines ownership transfer
for object results, current-world borrows, retain and release, and moving
an exception out of and back into the indicator. In its graph model a
pending exception owns a root. The `indicator_transfer` equivalence moves
this root between the indicator and the caller. A concrete binding must
also supply its own handle interpretation and machine invariants.

## Following a size call

1. [Runtime/Length.v](../theories/Runtime/Length.v) specifies the pure
   `length_call` relation with a bound on successful lengths.
2. [Iris/Size.v](../theories/Iris/Size.v) lifts it to `generic_size_spec`.
   An unknown receiver gives a bounded length or an exception. For a known
   tuple, `run_tuple_size` uses a fractional object fact and a proof about
   the selected slot. The slot premise matters because a tuple subclass
   can override `__len__`.
3. [CAPI/Binding.v](../theories/CAPI/Binding.v) supplies the Caesium WP,
   argument and result encodings. It also proves equivalences to the
   existing reference and exception contracts.
4. [CAPI/Size.v](../theories/CAPI/Size.v) proves `size_spec_equiv` in both
   directions. The C client lemmas now follow from the generic rules.
   `wp_size_known_tuple` recovers the exact item count as a C integer,
   preserving the tuple fact, receiver and runtime. The
   [length client](../examples/length/Proof.v) still uses the original
   contract.

## Other specializations

[Iris/Truth.v](../theories/Iris/Truth.v) handles truth tests with three
possible routes. The boolean slot takes precedence. The length fallback
converts a successful length into a boolean and preserves any exception.
The default route returns true with the original world. The
`implement_truth` proof connects these cases to the pure relation.
[CAPI/Truth.v](../theories/CAPI/Truth.v) maps the same logical result to
the integer encoding for either `PyObject_IsTrue` or `PyObject_Not`.

[Iris/ObjectCall.v](../theories/Iris/ObjectCall.v) adapts an entry point
that returns an owned handle into one with a logical object result.
`owned_call_equiv` shows that a successful call transfers an ownership
resource with the handle. Failure returns the absent value and the runtime
with a pending error. [CAPI/ObjectCall.v](../theories/CAPI/ObjectCall.v)
specializes the adapter to C.

[Iris/Number.v](../theories/Iris/Number.v) uses the same single-slot
dispatch contract for unary numeric operations and hashing. A known
integer handler determines the payload on success while allowing errors.
A missing hash slot has the same effect as the unhashable handler.
[CAPI/Number.v](../theories/CAPI/Number.v) proves the corresponding
contract equivalences for owned object results and scalar hashes.

[Iris/Calls.v](../theories/Iris/Calls.v) covers callbacks without arguments,
with a positional tuple or with positional and keyword arguments. A known
handler can determine both the result and the final world. The
[Caesium rules](../theories/CAPI/Calls.v) also prove that attempting to
call a non-callable yields a null result and a pending exception.

[Iris/Iteration.v](../theories/Iris/Iteration.v) distinguishes a yielded
object, normal exhaustion and an exception. If the advance operation raises
`StopIteration`, cleanup can change the world before the caller sees
exhaustion. Other errors remain pending. The
[C equivalence](../theories/CAPI/Iteration.v) preserves this distinction
even though exhaustion and failure both return `NULL`.

## Other implementation languages

A future Rust binding could instantiate the same logical rules with its
own WP, handles, representation invariant and implementation proofs. A
proof linking a C caller directly to Rust code would additionally need
an interoperability theorem. Neither is assumed here.
