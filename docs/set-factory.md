# Creating and measuring sets

`PySet_New(NULL)` and `PyFrozenSet_New(NULL)` allocate empty tables
in the [set store](set-storage.md). The C null pointer selects this
case. Calling either function with the Python object `None` asks for
iteration and can raise `TypeError`.

## Graph implementation

`Runtime/SetFactory.v` models a bounded allocator with one reserved
identity and two distinct class objects. A free reservation permits
allocation only with a live class. On success, the object record and
empty table are installed together under the chosen class. The
constructor publishes one strong root. A second call after the slot
has been used raises the reserved allocation error without modifying
the existing table. The capacity bound and the error instance belong
to this implementation profile. The general API leaves allocation
and iterable construction to the selected collection model.

`Iris/SetFactory.v` implements both branches using the authoritative
graph and a rooted exception indicator. The reservation includes its
own reference to the exception instance. Raising acquires an
independent root. Clearing the error can therefore release the
indicator without invalidating the reserve. `Iris/FactoryRun.v`
exchanges the reserve for an empty-pop exception while preserving the
returned set and its storage. `Iris/FactoryExample.v` builds both
classes from an initial metaclass and executes creation, size,
a second allocation attempt, an indicator read, a clear and the
reserve exchange.

`Runtime/SetFamily.v` and `Iris/SetFamily.v` derive the public
read and mutation contracts from the stored class. Both classes
admit membership and size reads. Public updates require a mutable
receiver. The CPython exception for adding keys to a brand-new
frozenset that has never been shared needs a private construction
protocol. The public rules give no such permission.

## Temporary references

`TemporarySize` composes an owned result with a direct size getter
and a release. For every successful constructor outcome, a client
must prove that this particular result has a valid payload size in
the resulting world. A loan provides access to that payload and
recovers the original strong reference for release. The integer is
saved before release, so the postcondition can describe arbitrary
finalizer effects while still returning the observed size. Failure
skips both the read and release and preserves the pending error.

`Iris/FactoryMeasure.v` runs this composition in the graph profile.
Dropping the last root defers collection. The table still occupies
its slot and another attempt reports exhaustion. The composed C
proofs in `examples/collections/SetFactory.v` use the same pure
reductions through the ABI contracts. The known failure proof
requires no contracts for either skipped function. The constructor
input and payload receiver predicates are separate, permitting a
binding limited to null inputs while retaining an ordinary size
getter.

`examples/collections/check_collections.py` exercises both compiled
clients on CPython. It checks pointer nullness, duplicate keys,
reference counts, release of the last references to three generated
keys, and the original exception when hashing fails after a prior
insertion. The iterable cases exercise the general API. The
null-input allocation proof uses no iteration or hashing assumptions.
