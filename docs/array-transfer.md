# Moving iterator results into a fresh sequence

A source can own a queue of references to the objects it will yield.
`Iris/QueueSchedule.v` separates those roots from both caller roots and
occurrences retained from earlier calls. Its authoritative multiset counts
each occurrence, so two yields of one object contribute two tokens even if
the caller also owns that identity.

## Successful transfer

`Runtime/ArrayTransfer.v` describes a fresh, exact-size builder with a
prefix of initialized slots. The next index is the length of the prefix.
The proof shows that this slot is vacant and writing it extends the prefix
by exactly one. A partial builder with a vacant slot has no complete
contents. The empty input requires no writes.

`Iris/ArrayTransfer.v` uses the existing `create_builder`,
`fill_empty_slot` and `publish_builder` rules. Each fill trades one root
for an edge in the graph. On publication the caller receives the new
object's root and the complete shape permission. Every older live
object retains its original graph entry and payload table row. The
`read_back` rule borrows a slot and promotes it to an independent strong
reference, including when several slots contain the same identity.

## Interrupted transfer

`Runtime/QueueSchedule.v` extends the [finite failure
analysis](array-failure.md) to lists of arbitrary identities. Its
`partition` lemma splits a failed input into a retained prefix, a block
to release and an unread suffix. For every projection of identities
onto the finite example objects, the successful and failed views agree
with the evaluator. The projection can map many identities to the same
object.

The queue implementation consumes the release block, moves the retained
prefix to the earlier retained references and preserves every unread
occurrence. This is a staged implementation. It calculates capacity and
failure decisions before committing the completed payload to a fresh
graph entry. The rules concern the logical ownership transfers at the
collection boundary. They assume no reentrant callback that can observe
intermediate storage.
