# Fresh snapshots from a finite iterator

`GraphCollection` implements a finite, single-pass source with a queue of
owned references. The graph can hold previously produced snapshots while a
caller builds another one. An older snapshot keeps its identity, shape and
contents. A repeated yield contributes another slot, including when an item
is the source itself.

## Runtime and ownership

A state contains a sequence heap, unread occurrences, retained occurrences
and distinct candidate identities absent from the graph. A successful call
uses the next identity for a fresh list or tuple. Every slot is filled by
the [transfer rules](array-transfer.md). If there is no candidate, a
preexisting memory exception becomes pending and the input stays intact.
An iterator or resize failure instead uses the [failure
schedule](array-failure.md). The staged implementation can reuse the
unpublished reservation on a retry.

`Runtime/GraphCollectionAPI.v` specializes the sequence routes of the
shared collection model to the designated source. The source has no list
or tuple payload. The resulting list and tuple records use their
configured classes. Other operations remain parameters of the model.

`Iris/GraphCollection.v` tracks the caller's root multiset, the queue,
retained references and the pending indicator separately. It gives the
caller a full shape permission on success. `Iris/GraphCollectionAPI.v`
derives the ordinary `collect_spec` for this receiver, with a realizable
logical handle binding. The public rule hides the extra permission.
`Iris/GraphCollectionDrop.v` proves that an independently supplied root
can be released without spending an occurrence owned by the queue or
indicator, even when all those identities coincide.

The `GraphCollectionExample` proofs initialize the graph and check a retry.
After a failed growth the first two occurrences are retained, the third
is released and two items remain unread. One unread occurrence is the
exception identity. Clearing the exception spends only the indicator
root. The successful retry publishes a tuple containing both the source
and that same exception object.

## One C client with two calls

`client_remaining_list` holds the tuple produced by
`PySequence_Tuple(receiver)` while calling `PySequence_List(receiver)`.
It decrements the tuple even if the second call fails. The generic
`wp_remaining_client` allows either call to change the world and lets
the final decrement run callbacks. A first-call failure skips both the
second call and cleanup.

`examples/collections/Remainder.v` specializes the generated client to a
single-pass source and deferred collection. With two successful allocations
the first snapshot contains all the original input, and the second is an
empty list. With just one reservation the list call fails and leaves the
memory exception pending. `Iris/GraphRemainder.v` checks both the generic
call protocol and the exact change in root multiplicities. The tuple's
caller root is gone on either exit from the second call.

The native regression also checks a restartable iterable and verifies
temporary lifetime across second acquisition, including exceptional
return. It uses ordinary CPython and does not inject allocator failures.

This graph profile stages writes and defers reclamation. It assumes a
known finite source, no reentrant changes during transfer, and fresh
identities even for an empty tuple. It proves a logical implementation of
the contracts. The C proof separately assumes those contracts at the API
entry points.
