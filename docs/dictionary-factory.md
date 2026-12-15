# Fresh dictionaries and shallow copies

`Runtime/ContainerAllocation.v` and `Runtime/ContainerPlan.v` describe a
bounded allocator over the object graph and dictionary and sequence stores.
An allocation specifies a fresh identity, the class of the object and its
payload. Payloads can be dictionary rows or list and tuple elements. The
allocator checks each step against the graph produced by previous steps, so
a later object can refer to an earlier one. It publishes the entire result
only if every check succeeds. The configured failure exception is reserved
in advance. An unavailable identity, invalid class or missing reference
leaves all stores unchanged. These checks define one implementation policy.

The matching Iris rules update the authoritative graph and the payload
stores, provide writable facts for every allocated record and publish a
single new root for the caller. The remaining references are edges inside
the heap. The abstract binding has no C pointer representation. Its
realizability proof produces an Iris update for every admitted continuation.
It does not verify an allocator written in C or Rust.

## Dictionary operations

`DictFactory` instantiates this allocator for `PyDict_New` and `PyDict_Copy`.
An empty creation gets a fresh regular dictionary. A successful copy
allocates a distinct table with the same live entries in insertion order,
sharing the actual key and value objects. The allocator compacts holes in
its own table representation. No particular CPython table layout or
`PyDict_Next` cursor positions on the copy are implied.

`Iris/DictFactoryExample.v` bootstraps a dictionary containing itself and a
deleted slot. After copying, it removes the self entry from the source and
releases the detached references and the original caller root. The copy
still keeps the source reachable. A subsequent attempt to reuse the
occupied identity sets the pending exception and preserves both tables.
`examples/collections/Factory.v` specializes the generated C clients under
these API contracts. The native tests also check object identity, reference
counts and independent mutation.

## When direct copying applies

This specialization assumes a stable snapshot with no observable callbacks
from allocation or row transfer. In CPython 3.13.15, `copy_lock_held` in
`Objects/dictobject.c` handles empty, split-table and eligible combined-table
copies directly. The fallback uses `dict_merge`. Two native regressions in
`examples/collections/check_collections.py` exercise its limits.

* A nonempty dictionary subclass with a custom iteration slot can cause
  `keys` and `__getitem__` calls. The test clears the source in `keys` and
  supplies a synthetic entry through `__getitem__`.
* Even an exact dictionary can be sparse enough to take
  `dict_dict_merge`. Reinsertion reuses the cached hash, yet a collision
  can invoke equality and propagate a user exception. The test removes 30
  entries and then makes the two surviving keys reject comparison.

The general collection contract leaves these effects to its materialization
relation. Using this allocator for a concrete runtime requires proving
that the relevant calls meet the direct-copy assumptions.
