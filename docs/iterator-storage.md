# Iterator ownership and reentry

[Runtime/IteratorStorage.v](../theories/Runtime/IteratorStorage.v) gives
the [iterator relations](iterators.md) a concrete object-graph model.
A cursor table shares the [sequence world](storage.md). The table tracks
each iterator's identity, class and position separately from the contents
of its source.

| Position | Strong edges held by the cursor |
| --- | --- |
| `AtIndex source n` | The sequence |
| `Until function sentinel` | Both the callable and the sentinel |
| `Exhausted` | None of the source objects |

The class edge remains present while the iterator is alive. The direct
indexed profile applies when looking up an item reads published list or
tuple storage. Each probe reads the current contents. The structural
feature projection covers sequence and iterator checks. A subclass
with custom item access needs the general callback semantics in
[IteratorObjects.v](../theories/Runtime/IteratorObjects.v).

## Yield and exhaustion

[Iris/IteratorStorage.v](../theories/Iris/IteratorStorage.v) gives a
successful allocation an iterator root and exclusive control over its
active position. `yield_at` advances the position, transfers an
independent root for the returned item and preserves the caller's share
of the sequence. The proof uses the public `next_call` relation.

`detach_sources` takes a temporary root for every old source edge before
removing those edges. It freezes the position as exhausted and makes a
persistent fact available to callbacks. `release_detached` passes all
temporary roots to the cleanup operation. A reentrant call can then see
an exhausted iterator even while the old source references are still
being released.

The persistent fact describes an identity's history. A caller still
needs a live iterator. `retire_terminal` proves that an unreachable
exhausted iterator can retire, and `retired_invisible` shows that the
archived entry no longer supplies an observable position.
`run_terminal_next` combines a live root and exhaustion fact with the
[generic iterator contract](../theories/Iris/Iteration.v).

## Two timings for the same append

Both examples start with a list of length `n` and an active cursor at
index `n`, below its index limit.

* In `append_then_yield` the list grows first. The next probe returns
  the new item with its own reference.
* In `append_during_release` the next probe first encounters the end
  of the list. Dropping the detached source triggers an append. The list
  grows, but this iterator and every later next call on it stay exhausted.

These example proofs take the error and release effects as premises.
`past_end_stop` also allows constructing and dismissing the bounds
exception to change the world. The sources detached are those present
after those changes.

For callable iterators `reentrant_call` covers a callback which
recursively exhausts its own iterator. The outer call releases the
temporary result and skips comparison with the former sentinel. The
caller keeps the iterator rooted throughout.
