# Constructing a set from an iterable

`PySet_New` and `PyFrozenSet_New` share a constructor in CPython 3.13.15.
In `Objects/setobject.c`, `make_new_set_untracked` reserves a destination
before `set_update_local` chooses its path. The choice observes the
post-allocation world. All set instances including subclasses and exact
dictionaries have storage paths. Dictionary subclasses enter the normal
iterator path. The constructor tracks the destination after filling it.

`Runtime/IterableSet.v` extends any collection model on calls where every
successful allocation selects the ordinary iterable path. A null input
retains the base model's existing [empty-set rules](set-factory.md).
Other inputs outside that profile also retain the base model. The
allocation, insertion and release effects and the final tracking transition
are parameters. They can expose user callbacks, errors and mutations.

## Order and ownership

`Runtime/ConsumeIterator.v` implements the control flow of
`set_update_iterable_lock_held` as a reusable stream consumer. Every
iteration uses a new world. The iterator must still be valid at each read.
The destination must support insertion in the world *after* a read yields
a key. `Runtime/IteratorDispatch.v` supplies the normalizing iterator
entry corresponding to `PyIter_Next` in `Objects/abstract.c`.

| Outcome | Actions |
| --- | --- |
| Allocation fails | Return the allocation error |
| Opening the iterator fails | Drop the destination with the error pending |
| Insertion succeeds | Drop the yielded key and read again |
| Insertion fails | Drop the iterator, key and destination in that order with the error pending |
| Iteration fails | Drop the iterator and destination with the error pending |
| Iterator raises `StopIteration` | Clear the exception, drop the iterator and track the destination |
| Iterator returns a clean end | Drop the iterator and track the destination |

The borrowed source survives every path. The iterator owns a separate
reference even when it aliases the source. Each release may run a
finalizer. The release contract preserves the pending indicator while
allowing the resulting world to change.

`Iris/ConsumeIterator.v` proves the body under a guarded loop unfolding.
There is no fixed bound on callbacks in that rule. It gives partial
correctness, so an infinite stream need never yield a constructor result.
`Iris/BoundedLoop.v` also proves a finite implementation when every back
edge decreases a natural-number rank and the initial rank is bounded.
`Iris/IterableSet.v` composes consumption with allocation, rollback,
tracking and publication of an owned result.

## Executable logical cases

`Runtime/IterableScenario.v` and `Runtime/IterableChecks.v` specify six
deterministic scripts covering both forms of exhaustion and all four
failure points. Events are stored most recent first. The examples with a
successful open yield one resident before testing the next read or a
rejected key. Each release records its pending exception. The second read
is terminal, which justifies two steps of unrolling for these scripts.

`Iris/GraphTransition.v` transfers roots and updates the indicator over a
fixed pool of reserved identities. `Iris/IterablePool.v` allocates a closed
pool. `Iris/IterableBindings.v` implements the primitive operations,
including the raw read, exception test and clear. `all_cases` in
`Iris/IterableScenario.v` derives a result and its ownership by running
the composed binding under a basic update. The pool stays fixed, with
set contents and tracking represented by the event log. Allocation and
hashing are scripted effects here. The [storage model](tuple-set.md)
separately treats allocation and actual key insertion for tuple inputs.
No concrete CPython allocator or collector is verified by these scripts.

`examples/collections/Iterable.v` proves the generated C forwarders
against a source-specific API premise, and derives the generic ordinary
case from the full API contract. On constructor failure the size and
membership clients return `-1` without calling a second operation or
releasing a nonexistent result. Their failure rules need no contracts
for the skipped operations.

`check_collections.py` tests both constructors and both composed clients
against the pinned interpreter. Python finalizers record the cleanup
order and exception identity. The test removes references from traceback
locals so the C temporaries can be the last roots. A weak reference and
`gc.get_referrers` check the half-built set stays hidden during filling.
That GC observation and the subclass dispatch tests are specific to the
pinned source.
