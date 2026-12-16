# Resolving truth to a size method

The [graph truth rules](graph-truth.md) describe a successful length
lookup by its protocol. A CPython function pointer needs more detail.
For example, a list and a tuple can both supply `mp_length` while
pointing to different code.

[ResolvedTruth](../theories/Runtime/ResolvedTruth.v) performs both
lookups in a single selection. If a Boolean method or a singleton
answer applies, it selects that branch directly. Otherwise it takes
the method from the mapping suite when present, then tries the sequence
suite. The resolved target identifies the actual size operation.
The resulting dispatch relation is equivalent to the protocol view
for every output and final world. This includes missing slots and
callbacks that mutate and raise.

## From a logical handler to a function pointer

[The shared Iris rules](../theories/Iris/ResolvedTruth.v) prove
equivalence of the two truth contracts for an arbitrary binding.
A runtime supplies a Boolean callback for its selected receivers and
handlers for length methods in the two suites. The length contracts
are exactly those used by size dispatch. The rules cover immediate
answers separately.

[ResolvedDispatch](../theories/Iris/ResolvedDispatch.v) implements the
single lookup over the authoritative graph with
[GraphSize](../theories/Iris/GraphSize.v)'s size handlers. Its
`nested_read` lemma transfers a continuation proof from the single
read to the earlier implementation that performs a second lookup.
The first read restores the state before the second lookup. Neither
path keeps a borrowed table across a callback.

The [Caesium bridge](../examples/length/ResolvedTruth.v) instantiates
the pinned CPython proofs of truth, negation, all three size protocols
and their aliases. A single address map sends the four size targets
to code. That map may assign the same address to multiple targets.
The caller still supplies the table access rules, code entries and
handler proofs. For this profile the different size diagnostics
all report the graph's type-error identity without changing the graph.

## Mixed operands

[ResolvedExample](../theories/Iris/ResolvedExample.v) checks one heap
with two list subclasses, a nonempty exact list and an empty exact tuple.
All four operands use the same method installation and runtime.
The first three truth tests choose mapping length. They need three
different method identifiers. The last test calls a Boolean method
which appends its own receiver and reports true.

| Expression on rooted identities | Selected method | New result root |
| --- | --- | --- |
| List 12 OR tuple 13 | Stored list count | 12 |
| Tuple 13 AND subclass 14 | Stored tuple count | 13 |
| Subclass 14 OR subclass 8 | Inherited mapping method | 14 |
| Subclass 8 AND list 12 | Boolean method | 12 |

All four results remain live after the self-append. The
[native regression](../examples/length/check_length.py) checks pointer
identity, the skipped sequence callback, the extra list edge and the
retained references. It checks identity alone for the empty tuple,
which can be immortal on CPython.
