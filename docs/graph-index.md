# Reading the list produced by a graph conversion

The [snapshot client](snapshot-index.md) now has an implementation in the
[finite iterator model](graph-collection.md). The C proof uses the public
API contracts. The logical implementation proves the corresponding Iris
contracts using object identities as handles.

## Indexing

`Runtime/GraphIndex.v` distinguishes a missing storage row from a failed
lookup inside a known row. A hit is live because the row agrees with the
object graph and the graph is closed. An out-of-bounds lookup uses a live
exception reserve. The profile requires the implementation's index-error
relation to select that reserve and preserve the rest of the world.

`Iris/GraphIndex.v` reads the sequence table through `storage_read`, then
uses the same missing-item check as the [tuple
implementation](tuple-implementation.md). Both list and tuple payloads
support a borrowed read. A strong read acquires a new root only on a hit.
On a miss it leaves the newly installed exception root intact. The
implementation satisfies the shared `Array.read_spec` and promotion
contract, and each binding has a realization proof.

## Putting the calls together

`Iris/GraphSnapshot.execute` runs the three generic operations over this
implementation. The final state uses deferred reclamation.
`GraphSnapshot.exact_roots` keeps the full payload permission, then runs
the additional [retirement step](snapshot-retirement.md). A conversion
failure skips the lookup and leaves no temporary to retire.

`GraphIndexExample` starts from an initialized graph. The examples cover
a repeated item, the source itself as an item, a negative index and a
failed conversion after some yields. In a retry, the previous exception
identity is also an ordinary yielded object. A successful read gives
the caller a root for the object with a clear indicator. A past-end read
puts a root for that same identity in the indicator.

`examples/collections/Snapshot.v` specializes the generated C client to
the computed result and world. The theorem assumes the conversion, read,
loan and decrement contracts for the C entry points. It makes no
representation or interoperability assumption connecting the logical
handles directly to C addresses.
