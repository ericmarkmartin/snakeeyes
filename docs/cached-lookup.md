# Querying a copied set

The [copy constructors](merge-set.md) transfer the hash saved in a
set, frozen set or exact dictionary. The [membership client](set-membership.md)
then asks the search key for its current hash. These values can differ.
In particular, `set_lookkey` in CPython 3.13.15's `Objects/setobject.c`
compares hashes before checking identity. A key that changes its hash
can miss even when it is the very object stored in the copy. This
example deliberately violates Python's expectation of stable hashes
to exercise the lookup protocol.

## Which world is queried?

`Runtime/CachedLookup.v` proves a lookup rule using the hash probe
protocol on a compact logical table. Each successful probe must match
both the key and its saved hash. This profile compares distinct keys
unequal with no effects. Its probe order is linear. It covers copies
with unrelated stored hashes and a table that has been cleared.
CPython's physical bucket layout and arbitrary equality callbacks are
outside this reduction.

The key's hash callback can change the table before probing starts.
`Runtime/CachedMembership.v` combines the constructor, query and final
release. The generic success theorem uses the contents *after* hashing
and requires the compact table invariant at that point. A hash failure
bypasses the probe. Release runs with the actual pending error and can
change the world. `examples/collections/Cached.v` applies these rules to
both generated C clients.

## A callback with an alias

`Runtime/HashReentry.v` specializes the callback to one that can find
a mutable copy containing this key and clear it through that alias.
It may return an ordinary hash, return a changed hash, or raise the
key itself when it is an exception instance. A frozen copy is left
intact. The graph models exception identity, while validity as an
exception instance is a premise of this profile.

`Iris/CachedLookup.v` and `Iris/HashReentry.v` implement the lookup on
the object graph. The callback acquires its own temporary root for the
copy. It detaches every resident edge, drops each root, then releases
the alias before returning the hash or installing the error.
`Iris/CachedMembership.v` composes this with construction and release.
The graph backend defers collection. Reusing the single occupied
allocation slot reports a memory error without invoking the query.

`Iris/CachedExample.v` starts from an exact dictionary with a deleted
cell. It checks a hit, a stale hash, a reentrant clear, and failure.
The key remains a dictionary edge and a caller root while a separate
root holds it in the pending indicator. The example probes and clears
that error, retries, and receives the memory error.

The native tests query a key copied from each of the three source
families. They count hash calls, check source preservation and reference
balance, and verify the identity of the raised exception. For the
mutable case the callback finds the temporary through
`gc.get_referrers` and clears it before returning or raising.
