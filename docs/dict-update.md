# Dictionary mutation and reentrant cleanup

`PyDict_SetItem` and `PyDict_DelItem` use the built-in dictionary
storage even on a subclass with overridden assignment hooks.
`Runtime/DictUpdate.v` specializes the `DictStorage` route of the existing
write model. `other_write` preserves its attribute and item routes.
The profile covers unwatched combined dictionaries under the GIL. It
does not specify shared split keys, watcher callbacks or concurrent
mutation in a free-threaded interpreter.

## What survives a callback

The setter takes two additional strong references **before** computing
the query hash. It checks for the empty-keys shortcut in the world left by
hashing. Otherwise it calls the [shared probe](hash-probes.md) with that
hash. Deletion starts directly with hashing and uses the same probe.
A retry after a resize or a resident's finalizer does not recompute the
query hash. A successful comparison against an unchanged resident picks
up the value in the latest world, including a value overwritten by the
comparison itself.

The postcondition separates the world after the table edit from the one
after cleanup. The table below gives the order of the strong references
released **after probing**. The probe has its own temporary for the key
under comparison.

| Path | Effects and references released in order |
| --- | --- |
| Set, hash error | Extra query key, extra incoming value |
| Set, empty-keys allocation error | Extra query key, extra incoming value |
| Set, comparison or regular insertion error | Extra incoming value, extra query key |
| Set, new row | Both extra references transfer to the table |
| Set, existing row | Keep the resident and its position, publish the incoming value, release the displaced value, then the extra query key |
| Delete, hit | Detach the row, then release its resident key and its value |
| Delete, miss | Construct the missing-key exception from the query |
| Delete, hash or comparison error | Propagate that exception without a storage edit |

A same-value replacement skips the table edit but still releases the
extra references. A pending exception remains pending across either
release, including when the two references alias. The regular insertion
primitive can allocate, compact or convert the layout, including when a
callback has just cleared the table. Allocation errors and user exceptions
need not roll back changes made by earlier callbacks.

These choices follow CPython 3.13.15 `Objects/dictobject.c`,
`setitem_take2_lock_held`, `insert_to_emptydict`, `insertdict`,
`insert_combined_dict`, `delitem_knownhash_lock_held` and `delitem_common`.

## Proofs and executable cases

`Iris/DictUpdate.v` composes the hash and known-hash bindings, the storage
operations and the pending-preserving drop rule. `implement_update`
delivers the generic write contract used by `WriteLoan.export_set` and
`WriteLoan.export_delete`. The original loans are separate from the
references owned by the dictionary. `Iris/ReleaseAll.v` consumes a list
of roots in order, with one resource per occurrence.

`Runtime/UpdateOverride.v` uses the interpreted hash and equality methods
of `ProbeOverride`. One trace installs a value, then its predecessor's
finalizer changes it again. Another deletes a row, then the resident's
finalizer inserts the query and the old value's finalizer updates that
new row. Both operations report success. The memory-failure variants
exercise both release orders and use a modeled allocation failure.

`examples/mutation/Dictionary.v` proves the generated C forwarders against
these traces. `check_mutation.py` runs the collision, resize, reentrant
clear, identity, reference-count and exception cases against CPython.
It does not inject allocator failures. The implementation rules are
conditional on the declared binding contracts. They are not a proof of
the CPython dictionary source.
