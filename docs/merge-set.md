# Copying cached hashes into a new set

`PySet_New` and `PyFrozenSet_New` have paths that bypass a source's
iterator. In CPython 3.13.15, `set_update_local` in
`Objects/setobject.c` dispatches to `set_merge_lock_held` for any set
or frozen set, including subclasses. An empty destination can copy
occupied buckets directly or rebuild with `set_insert_clean`. Both
paths reuse the recorded hashes, skip deleted entries and perform no
equality callbacks. They also reset the destination's pop cursor.

For an exact dictionary, `set_update_dict_lock_held` visits the active
cells using `_PyDict_Next`. It inserts the resident key and stored hash
through `set_add_entry`. A collision can still invoke a Python comparison,
so the direct transfer proof for dictionaries requires distinct saved
hashes. Dictionary subclasses take the [ordinary iterator path](iterable-set.md).

## Model and bindings

`Runtime/CachedSet.v` extracts key and hash pairs from a table.
`Runtime/CachedSource.v` provides two read-only views.

* A registered set uses its resident hashes directly. No assumption is
  made that invoking the key's current hash method would agree.
* A dictionary needs the exact built-in class and pairwise distinct
  recorded hashes. The dictionary cells store identities and holes.
  A separate parameter supplies the historical hash for each dictionary
  and key identity. This profile assumes a single recorded hash per
  identity in each dictionary. Sources outside the profile retain the
  underlying constructor semantics.

`Runtime/MergeSet.v` reuses the [bounded allocator](set-factory.md).
The reservation covers the entire destination table. Exhausting the
reservation reports the memory exception before key transfer. This
backend gives no separate resize-failure case. It compacts the active
pairs into a linear prefix with spare capacity. The resulting table
retains the hashes, drops tombstones and stores the key as its own
value. This is a logical layout. CPython's physical bucket order can
differ. For the common-hash profile, the copy also satisfies the
invariant for the existing lookup and mutation proofs.

`Iris/CachedSource.v` reads the source through fractional set or
dictionary facts. `Iris/CachedSet.v` pins each key, consumes its new root
to install the corresponding destination edge, and preserves the source
edges. `Iris/MergeSet.v` proves the resulting constructor contract.
`Runtime/MergeCount.v` and `Iris/MergeCount.v` connect the transfer to
a size query followed by release of the temporary.

## Examples

* `Iris/MergeExample.v` constructs a set from repeated, colliding tuple
  items. Deleting one item leaves a tombstone. Copying into either
  class yields a clean table of four entries. A lookup confirms that
  the removed item remains absent. A second construction exercises
  allocation failure with the original source still held.
* `Iris/MergeDictionary.v` builds an exact dictionary with a deleted
  cell and the dictionary itself as one of its values. The new set
  contains just the two active keys. The original cells and stored
  hashes are retained.
* `examples/collections/Merge.v` proves the generated C forwarders on
  success and exhaustion and the exact count after a successful copy.
  The release rule allows a finalizer to change the world.

The native tests disable hashing after constructing the sources. They
check set subclass overrides, colliding keys, holes, frozen inputs,
reference counts and cached hashes. For a dictionary with two colliding
keys they observe a comparison exception. This last test demonstrates
why the dictionary proof has a collision guard.
