# Mutable sets, collisions and deletion

The public set contracts in `Runtime/Mutation.v` support multiple
implementations. The model here follows CPython 3.13.15's
`Objects/setobject.c` under the GIL. It covers ordinary mutable sets
and subclasses through the built-in operations. The separate
`PySet_Add` case for a fresh, uniquely referenced frozenset is outside
this profile. `PySet_Contains` can still read a frozenset.

## Insertion

`Runtime/SetInsertion.v` shares the [hash and comparison protocol](hash-probes.md).
After hashing the query once, `set_add_entry` retains it before doing
any comparison. The search remembers the last deleted bucket seen.
The first unused bucket ends a search only if that saved bucket is still
available. If a callback filled it, insertion restarts with the original
hash. A table or resident change after a negative comparison also
restarts the search.

Positive equality has a different rule. In `set_add_entry` the test
`cmp > 0` jumps to `found_active` before the saved table and resident
are checked. This has a visible consequence. A resident's `__eq__`
may remove itself, return true, and leave the set empty despite successful
`PySet_Add`. A subsequent `PySet_Contains` can return zero. The generated
`client_set_add_contains` exercises both calls, including a failure of
either hash. Its proof uses `Iris/KeyedThen.v` to reuse the arguments in
the actual intermediate world.

`Runtime/SetAdd.v` models the transfer of the extra key reference to
the chosen row. An existing key or comparison error causes that extra
reference to be released under the current exception indicator.
Reusing a deleted bucket leaves the fill count unchanged. Storing in an
unused bucket can trigger `set_table_resize` **after** publication.
An allocation failure then returns minus one with a pending memory error
while the key is still owned by the set.

`Runtime/EffectLoop.v` and `Iris/EffectLoop.v` give a reusable proof rule
for effectful iteration over a cursor. The language binding justifies a
guarded unfold across each back edge. `Iris/SetInsertion.v` carries the
query and set references through this loop, separately pinning the
resident across comparison. `Iris/SetAdd.v` derives the public insertion
contract from the hash, cursor, pin, publication, resize and drop
operations. These operations must be supplied and verified by the
runtime implementation.

## Removing an entry

`Runtime/SetRemoval.v` and `Iris/SetRemoval.v` distinguish three transfers.

* Discard unlinks the actual resident found by the validated search,
  preserves the pop position, and releases the former table reference.
* Pop scans from the saved position, wraps at the end of the table, and
  skips unused and deleted buckets. Success advances the position past
  the selected entry and transfers its root to the caller. An empty set
  takes the error path.
* Clear detaches all entries and resets the active table before releasing
  the old keys in ascending bucket order. A finalizer can add a new key.
  The next release still acts on the detached list, while a later pop
  sees the new table.

## Evidence and scope

`Runtime/SetOverride.v` instantiates the Python-defined hash and equality
traces, including exceptions, changes of allocation and a resident that
reinserts the query during finalization. `Runtime/SetLayout.v` supplies
a small table with explicit buckets, callbacks and an allocation failure.
`SetRestart.v`, `SetGrowth.v` and `SetCleanup.v` prove exact outcomes
for these states. The example uses capacity eight and forces its one
requested resize to fail. Successful resizing is an implementation
obligation in the general contract.

`examples/mutation/Sets.v` specializes generated C client proofs to
these cases. `check_mutation.py` exercises reentry, including the saved
tombstone being filled by a nested insertion, on the native wrappers.
The isolated full-header `probe.c` records the layout-sensitive cases.
It refuses the allocation for 32 entries on insertion of a fifth key,
restores the allocator immediately, and checks the exception, retained
key, membership and subsequent release. It also inspects the selected
tombstone, fill count and pop position. The probe is compiled separately
from the Stable ABI check. These regressions observe the pinned build.
They do not establish a C implementation proof for CPython's set table.
