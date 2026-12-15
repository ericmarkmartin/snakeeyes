# Reentrant release during list assignment

Replacing a list item transfers ownership in two steps. The incoming
reference first becomes an edge in the list. The displaced edge then
becomes a temporary root to release. On an invalid index the setter
releases the incoming reference first, then installs the index
exception in the world returned by the release handler.

[Runtime/GraphListRelease](../theories/Runtime/GraphListRelease.v)
proves this staging equivalent to the usual list assignment relation
for the graph store with a reserved index error.
[Iris/GraphListRelease](../theories/Iris/GraphListRelease.v)
implements it with a pluggable handler. The handler receives the
current list store with all permissions restored, the temporary root
and a clear error indicator. It can invoke nested API operations.
A handler that simply releases the root recovers the
[deferred implementation](graph-list.md).

## Deciding when to call the finalizer

[LastRoot](../theories/Runtime/LastRoot.v) checks the remaining root
multiset and every strong edge in the object graph. The proof includes
class, attribute, payload, extra and self-edges. The check excludes
exactly the root being released. Unread and retained iterator items
count as roots too. Cycles are left for [tracing](tracing.md).

The [example handler](../theories/Iris/ListFinalizer.v) watches one
identity and requires a rooted, nonempty target list. On the last
release it reads the first item through a strong lookup and appends
a copy. It releases that temporary read reference after the append
and clears any growth error before returning. Duplicating an existing
edge cannot make the watched object reachable again.
[GraphReentry](../theories/Iris/GraphReentry.v) proves that the
[exchange client](list-exchange.md) delays this effect. Its returned
root independently keeps the old item alive.

The handler defers reclamation. With the ordinary object's full
record permission, the separate retirement step leaves a permanent
tombstone. This example concerns last-root release of a single
object with no remaining incoming edges. Other policies, including
[cyclic finalizers that can resurrect their receivers](finalizers.md),
use different protocols.

## Observable behavior

[ListFinalizerExample](../theories/Iris/ListFinalizerExample.v)
constructs a list `[watched, other]` and proves the following cases.

| Operation | Outcome |
| --- | --- |
| Assign `value` at index zero | The finalizer sees `[value, other]` and leaves `[value, other, value]`. |
| Exchange instead of assigning | The list stays at two items until the caller releases the saved result. |
| Pass that saved result to a consuming setter at index −1 | Release appends the value before the index error is installed. |
| Keep a second copy of the watched item in the list | The first replacement preserves the remaining edge and skips the finalizer. |
| Try to append at the example's capacity bound | The finalizer handles the growth error and assignment still succeeds. |

[The generated C proof](../examples/indexed/Finalizer.v) uses the
public contracts. With the caller's root count hidden, it proves the
two possible successful list contents. The counted Iris implementation
chooses between them using its exact graph and ownership information.
[Native tests](../examples/indexed/check_indexed.py) exercise immediate
and delayed reentry using a Python finalizer that calls the C reader.
