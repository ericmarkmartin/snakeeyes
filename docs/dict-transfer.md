# Exact dictionaries with colliding keys

A dictionary with distinct stored hashes can use the direct
[copy rule](merge-set.md). Collisions during `PySet_New` and
`PyFrozenSet_New` can call equality, even though no key is rehashed.
The callback can change the source itself.

In CPython 3.13.15, `set_update_dict_lock_held` in
`Objects/setobject.c` first reserves space, then walks an exact
dictionary with `_PyDict_Next` from `Objects/dictobject.c`. It passes
each cached hash and borrowed key to `set_add_entry`. The latter
takes a reference to the key before probing. A comparison can delete
the dictionary's reference to that key. It can also remove a later
entry before the next iteration.

## Contracts

`Runtime/PopulateSet.v` and `Iris/PopulateSet.v` factor out allocation,
population, tracking on success, and release of the partial object
on failure. The [iterator branch](iterable-set.md) uses the same rules.
The dictionary specialization in `Runtime/DictInsertion.v` models the
initial capacity check separately from each insertion. Its `supports`
predicate describes the domain a specific implementation handles.
A fallback collection model covers other inputs.

`Runtime/DictTransfer.v` projects the cells in the world at the
start of each step. The stored hash can depend on the physical
position. The next cursor comes from the dictionary scan. If a
callback changes storage, the next scan starts at that cursor in
the new world. Only the core relation for finite executions is
assumed. A concrete implementation must justify the iteration
protocol and each insertion.

* `Iris/DictTransfer.v` separates the source and destination roots.
  Its read binding also supplies a root for the current key. The
  insertion binding consumes that root on every exit.
* `Iris/SetKnownHash.v` composes the existing probe and commit rules
  from that point. The search borrows the candidate, and commit
  installs its edge or releases the root. This path performs no
  hash method call.
* `Iris/DictInsertion.v` joins the preflight, loop and constructor
  proofs. `examples/collections/Dictionary.v` applies the result
  to the generated C wrappers. A failing constructor bypasses the
  caller's size query and reference release.

## Bounded graph implementation

The guarded rule permits arbitrary changes to the source consistent
with the callback protocol. A second rule in `Iris/BoundedEffect.v`
gives a finite implementation when a rank decreases. For dictionaries
the rank counts the physical positions remaining, including holes.
If successful insertions preserve or reduce the number of cells,
cursor progress proves the decrease. A terminal read accounts for
one extra iteration. This condition allows deletion and clearing.

`Runtime/GraphTransfer.v` and `Iris/GraphTransfer.v` derive the
layout and key liveness from the object graph. The binding pins each
candidate and reads the initial bound from storage. The graph proves
the bounded walk given a correct insertion binding and a proof it
preserves the bound. The saved hash still comes from an explicit
historical projection. These rules do not verify CPython's internal
bucket layout or its optimized resize policy.

## Native regression

The collections test starts with a deleted cell, a resident, a
candidate, and an unvisited suffix. A comparison clears the source,
including the candidate and the suffix. Returning false produces
two keys. Returning true keeps only the resident. Raising the
candidate preserves its identity through cleanup. Weak references
check that the suffix disappears during the callback and all keys
are eventually released. The tests run the direct and size-returning
clients for both set classes, with rehashing disabled.
