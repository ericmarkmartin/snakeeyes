# Membership and iterator search

The generated clients in `examples/search` exercise `PySequence_Contains`,
`PySequence_In`, `PySequence_Count` and `PySequence_Index`. Count and
Index acquire an iterator even if the receiver supplies a membership
slot. All four operations can consume a one-shot iterator.

## Dispatch and cleanup

`Runtime/MethodContains.v` specializes the search model to Python and
native membership slots. The Python path follows `slot_sq_contains` in
CPython 3.13.15 `Objects/typeobject.c`. It captures the descriptor target,
calls it with the key, releases it, tests the truth of the answer and
then releases that answer. A target of `None` raises a container error
after its release. An absent descriptor starts iterator search directly.
A failing getter propagates its exception. Native slots use the documented
zero, one and minus-one convention.

`Runtime/IterSearch.v` follows `_PySequence_IterSearch` in
`Objects/abstract.c`. It replaces a TypeError from iterator acquisition
with the sequence diagnostic. It uses the ordinary next protocol,
including clearing StopIteration, and compares each yielded item with
the key using Boolean rich equality, with the item on the left. Identity
can bypass equality methods. Item release precedes the loop decision.
All exits after acquisition release the cursor, preserving the pending
exception on failure. The count limit applies to matches. An out-of-range
index matters only if it would be returned.

## Iris proofs

`Iris/Loop.v` proves a guarded loop rule. The binding supplies the
control-flow step for each back edge. `Iris/Scan.v` proves the search
invariant without a fixed bound on the number of observations.
`Iris/IterSearch.v` assembles it from iterator acquisition, exception
handling, next, comparison and release rules. The binding must establish
`scan_safe` so that the cursor remains suitable for advancement whenever
the loop continues. This condition matters when a callback can change
the iterator's class or slots.

`Iris/MethodContains.v` proves the target and answer lifetimes and
exports the search rule over two handle loans. The existing
`CAPI/Search.v` equivalence connects it to the C calls. The proofs are
conditional on the primitive contracts and guarded loop implementation.
They do not verify the CPython C search loop itself.

## A count changed by a finalizer

`Runtime/ContainsOverride.v` starts with empty contents. The captured
target returns an object whose truth test succeeds. Releasing the answer
appends the key. The ensuing Count sees exactly that key, releases the
item, clears the stop exception and releases the iterator.
`wp_late_count` in `examples/search/Methods.v` proves a return value of
one for the generated two-call client. Its only comparison assumption
is that the key is identical to itself. The same file proves the early
return after a false answer or a failed getter.

`check_search.py` records the corresponding callback order on CPython.
Its immediate release timing is specific to the tested CPython profile.
The contracts express each release as a world transition and also
permit a runtime where a release leaves the contents unchanged.
