# A key comparison that empties its source

The [dictionary transfer rules](dict-transfer.md) admit a callback
that destroys the remaining contents of its input. Here the exact
dictionary starts with a deleted cell, two distinct keys with the
same saved hash, and an arbitrary suffix. Insertion of the first key
requires no comparison. The second insertion calls the resident's
equality method, which clears the dictionary.

| Comparison | Constructor result | Size client | Pending exception |
| --- | --- | --- | --- |
| Equal | The resident alone | 1 | None |
| Unequal | Both keys | 2 | None |
| Raises the candidate | No returned set | -1 | The candidate itself |

The source is empty in all three cases. The unvisited suffix never
becomes part of the new set. The result can be mutable or frozen.

## Pure reduction and graph implementation

`Runtime/DictCollision.v` derives the outcomes from rich comparison,
the insertion search, and commitment of the selected slot. Negative
equality requires the allocation token and the original resident to
remain current. Clearing the dictionary leaves that set entry intact.
`Runtime/CollisionFactory.v` proves a cursor invariant that restricts
the possible probes and shows that the physical source length never
grows. `Runtime/CollisionTrace.v` and `Runtime/CollisionCount.v` derive
the constructor and size outcomes, including the effect of releasing a
successfully constructed temporary.

The dictionary does not lend its payload to the caller for the whole
operation. `Iris/CollisionStorage.v` keeps the mutable dictionary
permission inside the runtime. Clearing first detaches the contents,
then releases one root for each occurrence of every key and value.
A self-reference contributes a root just like any other edge.

`Iris/DictCollision.v` pins the resident and uses the candidate
root already obtained from the dictionary walk. The callback can
release both original dictionary edges. A negative answer lets the
commit binding consume the candidate root to install a new edge.
Positive equality discards that root. Failure installs an independent
indicator root, then releases the resident and candidate pins. The
constructor drops its partial result without clearing that indicator.

`Iris/CollisionFactory.v` proves the shared constructor contract.
`Iris/CollisionRun.v` runs the direct and size clients using the
logical bindings. `Iris/CollisionExample.v` creates a concrete graph
with a self-reference and an unvisited key. After a failing comparison,
taking the pending exception recovers ownership of the candidate.
The example keeps this reference through another construction that
fails because its single allocation slot is occupied.

`examples/collections/Collision.v` applies the same pure reductions
to the generated C clients. When construction fails, neither the size
nor the membership client requires a contract for the skipped second
call or for the caller's decref. Native tests exercise those branches,
including an unreachable search key.

## Scope

This implementation specializes the first comparison to the behavior
in the table. It uses a compact table with a common hash, guarantees
room for the first two insertions, and defers garbage collection.
The implementation models exception identity and assumes the raised
key is a valid exception. The historical hash is a parameter of the
graph projection. CPython's physical buckets, its capacity reservation
strategy, and arbitrary comparison effects remain outside this
specialization. The C proof assumes the relevant API contracts, so
connecting a concrete runtime to this client still requires a binding
refinement or interoperability proof.
