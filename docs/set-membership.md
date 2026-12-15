# Membership in a temporary set

The generated clients `client_set_new_contains` and
`client_frozen_new_contains` construct a set, look up a key, release
the temporary and return the status. The two input objects may alias.

## The ownership rule

`TemporaryKey` composes an owned constructor with a two-argument
operation. Every successful constructor result must satisfy the second
operation's precondition in the world that the constructor returned.
This matters when iteration or hashing runs user code.

* A failed constructor has no result to release. The C theorem
  `wp_skip_lookup` needs neither a lookup contract nor a release
  contract. It preserves the constructor exception.
* A successful constructor lends the temporary for lookup. On a hit
  or miss, the client saves the integer, returns the loan and drops
  the temporary with a clear indicator.
* A lookup error still releases the temporary. The release starts
  after the failed callback and sees the pending exception. The
  contract permits further finalizer effects while preserving that
  exception. The C client returns `-1`.

The pure law `failed_at` exposes both possible histories without
requiring deterministic callbacks. `CAPI/TemporaryInt.v` shares the
stack store, pointer test and integer return across these clients and
the [size clients](set-factory.md).

## A graph implementation

`Iris/FactoryFamily.v` lifts membership, adding, discarding, clearing
and popping into the runtime used by both constructors. A valid table
entry plus the consistency of the authoritative store rules out an
unconsumed allocation reservation.

The [exact tuple model](tuple-set.md) gives a direct answer for
membership. A query succeeds exactly when its identity occurs in the
input tuple. Both classes use this rule. `Iris/SetMembershipExample.v`
executes a hit on a repeated key, a failed second allocation, and a
miss where the tuple and the query have the same identity and separate
logical roots. `examples/collections/SetMembership.v` verifies the
corresponding C call sequence under its ABI assumptions.

## A callback can find the new object

The CPython regression in `examples/collections/check_collections.py`
uses `gc.get_referrers` inside a resident's equality callback to find
its newly constructed mutable set. The C code has kept the pointer in
a local variable. Python can still inspect and mutate the set through
the tracked graph.

The cases exercise `set_lookkey` in CPython 3.13.15
`Objects/setobject.c`. Removing the resident during a true comparison
forces a fresh lookup and yields a miss. Resizing with the resident
still present repeats equality. A removed resident's finalizer can
insert the query itself, which triggers a second hash. Separate
regressions cover a hash failure, an equality failure and a constructor
failure. A temporary key's finalizer reenters the extension during
cleanup, and the original exception reaches the outer caller.

`Runtime/MembershipTrace.v` and `examples/collections/Callbacks.v`
specialize the generated mutable client to the existing
`ProbeOverride` traces. The proof assumes that construction has
delivered the trace's one-resident starting table. It derives the
lookup, callback and release order from that point. The Python
regression supplies an executable way to reach those cases. The
model leaves the implementation of `gc.get_referrers` abstract.
