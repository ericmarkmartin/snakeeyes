# Implementing tuple reads on the object graph

The Iris [example](../theories/Iris/TupleExample.v) starts with an empty interpreter,
allocates a two-element tuple containing the same object twice, and proves an
execution with the following observations.

| Operation | Result | Change in logical roots |
| --- | --- | --- |
| Direct lookup and promotion at −1 | Absent handle | Install a reference to the reserved exception |
| Inspect the exception | Its class | None |
| Clear the exception | Unit | Release the indicator's reference |
| Sequence lookup at −1 | Second item | Add one reference to the item |
| Sequence lookup at −2 | First item | Add another reference to the same item |
| Drop the tuple handle | Unit | Release one reference to the tuple |

The theorem `release_tuple_keep_aliases` then retires the tuple. The final
authority records exactly two references to the shared item and the original
reserve reference. The caller retains both item tokens independently.

## What makes this an implementation

[Realization](../theories/Iris/Realization.v) defines `realizable entry`.
Given a proof of `run entry a Φ`, an Iris basic update produces a witness
`b` satisfying `Φ b`. This property is useful for total logical operations.
Ordinary partial-correctness language bindings may also admit divergence.
They have no additional obligation to prove realizability.

[GraphHandles](../theories/Iris/GraphHandles.v) proves this property for
promotion and release by performing the corresponding authoritative root
updates. [GraphIndicator](../theories/Iris/GraphIndicator.v) uses a separate
ghost variable for the active exception identity. This distinguishes the
indicator from any other root of the same object. Swapping the indicator
moves the old reference to the caller. Replacement drops the old reference,
and raising acquires the new one first.

The [tuple implementation](../theories/Iris/GraphTuple.v) uses those operations
to establish `Array.read_spec` for borrowed and promoted reads and
`OptionalObject.promote_spec` for promotion. [TupleProtocol](../theories/Iris/TupleProtocol.v)
establishes `container_size_spec`, `generic_size_spec`, and `Sequence.get_spec`.
The [internal rules](../theories/Iris/TupleRoots.v) keep the exact multiset of
roots hidden by the public specifications. They let the example prove that
retirement is safe. The proof of `realize_two_reads` composes the realization
proofs, then `release_tuple_keep_aliases` uses it to obtain the final state.

## Scope

* [TupleView](../theories/Runtime/TupleView.v) reads only complete
  `TupleItems` payloads. A subclass can keep this payload and override
  both `__len__` and `__getitem__`.
* [GraphTuple](../theories/Runtime/GraphTuple.v) distinguishes direct payload
  lookup from protocol dispatch. Its protocol profile certifies the built-in
  slots for one class. Size and sequence clients must provide a fractional
  object fact for that class and a payload length within the selected
  maximum. Negative sequence indices add the length exactly once.
* This logical runtime reserves an exception instance, defers collection on
  release, and uses identities as handles. These are implementation choices.
  They impose no constraints on CPython exception allocation, machine
  addresses, reference counts or general subclass dispatch.
* The [Caesium clients](../examples/indexed/Tuple.v) reuse the pure
  relations and require their C entry point contracts. In particular
  `wp_tuple_negative_effect` preserves arbitrary index-failure effects
  including fresh exceptions and heap changes. Connecting the logical
  implementation to a concrete runtime still requires a representation
  and code refinement proof.
* The [native checks](../examples/indexed/check_indexed.py) compare negative
  indexing, retain two aliases past tuple destruction, and test a subclass
  whose length and indexing methods both override the built-in behavior.
