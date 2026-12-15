# Transferring iterator results into a sequence

The [sequence iteration](sequence-iteration.md) worker receives a live
iterator and a size estimate. `Runtime/ArrayDrain.v` describes the
remaining work with a cursor for the partial result. A list worker can
borrow the destination allocated by the caller. A tuple worker can own
and replace its destination while it grows.

| Stage | Ownership |
| --- | --- |
| Allocate | Produce a cursor on success. |
| Read | Preserve the iterator and acquire one reference for each yield. |
| Append | Transfer the cursor and the yielded occurrence together. Success supplies the next cursor, failure supplies an exception. |
| Finish | Consume the cursor. A successful tuple builder gives the caller a new reference. A list builder returns a status. |
| Cancel | Consume the still-owned cursor after a read error and preserve the exception. |

On append or finish failure the operation already took the cursor.
Calling cancel again would risk double release. Each operation specifies
the resulting world, so a failed resize can distinguish which references
it disposed of and which it retained. A failed transfer gives the loop
no permission to retry with the same owned occurrence.

## Ordering and callbacks

`Runtime/ArrayTrace.v` characterizes every finite execution by a prefix
of successful yields and transfers followed by exhaustion, a failed
read, a failed transfer or a failed finish. The prefix is an ordered
list of occurrences. Equal objects can appear more than once.
`Runtime/ArrayWorker.v` carries that trace through the surrounding
acquisition, hint and iterator release.

`Iris/ArrayDrain.v` threads the iterator reference, any borrowed
destination and a separate resource for partial storage through the
loop. It records the actual world after each callback. In particular,
the transfer proof receives the state returned by the read. The
guarded rule supports partial correctness without a fixed iteration
limit. The bounded rule instead takes a decreasing rank and an initial
bound, with a realizability proof for the finite implementation. Neither
rule uses the size hint to justify termination.

`Iris/ArrayWorker.v` connects these workers to the existing list and
tuple bindings. Its optional reader adapter uses the shared
`StopIteration` filter, including the effects of clearing a caught
exception. The next operation can depend on the captured slot.

## What a C client learns

`examples/collections/Drain.v` proves `wp_yielded` for the two generated
Stable ABI clients. The success postcondition relates the exact result
container to the ordered sequence yielded on the actual execution path.
It assumes that allocation starts with an empty initialized prefix,
successful stores append one item and finishing followed by iterator
release preserves the contents. These storage laws are explicit because
a callback during the last release could mutate exposed storage. On
failure the client gets the pending exception and the full transition
of the worker and its surrounding cleanup.

The [executable worker](array-program.md) instantiates these laws with
explicit growth, shrinkage and reference transfers. The proof of
[finite execution](array-execution.md) derives a sufficient bound from
the remaining input even if the length hint underestimates the result.
