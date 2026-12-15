# Clearing a dictionary when finalizers reenter

`Runtime/DictionaryClear.v` gives `PyDict_Clear` a release trace for
combined tables. It reads the occupied rows in order, installs the empty
dictionary, then releases each key followed by its value. Every release
sees the world left by the preceding one. Repeated identities have
separate obligations. No user object is released for a deleted slot.

The ordinary collection contract splits detachment and cleanup at the
empty world. It forgets which rows were just detached. The stronger
`trace` relation connects cleanup to the exact references from the
original table, and `trace_clear` proves that it implies the ordinary
postcondition. Both allow a nonempty final dictionary.

## Implementation and ownership

`Iris/DictionaryClear.v` obtains the active dictionary's exclusive table
permission from the runtime. Its caller holds a rooted handle to that
dictionary. Detachment replaces the old edges with temporary roots before
cleanup invokes any release callback. Each callback consumes one root,
has access to the full current runtime, and restores its exception
indicator. Two implementations defer collection entirely or perform the
refill below. The proof of the general binding also works for any release
operation implementing the specified relation.

`Iris/CurrentProjection.v` lets the implementation reuse a
[dictionary projection](dictionary-projections.md) while framing
exclusive permission for the receiver table. This applies to projections
that can run without mutating that table. Cleanup recovers the permission
inside the runtime before calling release hooks.

## Refill example

The first active release observes an empty dictionary. It installs the
released object as both key and value using a single borrowed root. Later
releases see that entry and leave it alone. `DictionaryRefill` proves this
for any list of references under a supplied activation predicate. The
predicate describes which releases run this hook in the execution being
verified. Deriving activation from reference counts or garbage collection
is outside this profile.

`Iris/DictionaryClearExample.v` bootstraps the object graph and runs the
clear and mapping-keys bindings together. Success returns a rooted list
containing the resurrected key. If list allocation fails, the pending
exception is set and the refill survives. `examples/collections/Clear.v`
proves the same two cases for the generated C client using the stronger
clear contract and the ordinary mapping contract.

In CPython 3.13.15, `clear_lock_held` and `dictkeys_decref` in
`Objects/dictobject.c` give this order for an ordinary unshared combined
table. This profile assumes no observable watch event before detachment.
Split and embedded tables can release references in a different order.
The native tests run two finalizers on a combined table with a deleted
slot. They check what each sees, that the subsequent keys call returns
the new entry, and that clearing it a second time does not finalize the
resurrected object twice.
