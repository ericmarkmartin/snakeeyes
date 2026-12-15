# Editing lists in the finite iterator runtime

A list obtained from [collection](graph-collection.md) now supports
`PyList_SetItem`, `PyList_Insert`, `PyList_Append` and `PyList_Reverse`.
It shares its store with [borrowed and strong reads](graph-index.md),
reference promotion and release, further conversions and
[retirement](snapshot-retirement.md).

## Who can write

`GraphList` keeps the full payload permissions for all published lists
and tuples inside the runtime. Each external handle only needs a root.
Two handles can denote the same list. A write checks the table in the
current world, opens one list permission, updates its object record
and row together, and restores the aggregate permissions. The other
rows and the iterator queue stay unchanged. Temporary private builders
can still be used inside a conversion.

`GraphListAccess` proves the existing read, retain, promote, release and
collection contracts for this runtime. The collection proof stores a
newly published row in the table before exposing the new root. Clients
can use the ordinary contracts without maintaining private write
permissions between calls.

## Root transfer

| Operation | Argument ownership | Strong edges |
| --- | --- | --- |
| Replace an item | Spend the incoming root | Install the new edge before releasing the displaced item |
| Reject an invalid replacement | Spend the incoming root before reporting the error | Preserve the old row |
| Insert or append | Return the argument root on either exit | Add an edge if growth succeeds |
| Reverse | No second argument | Reverse the sequence of edges |

`Iris/GraphListEdit.swap` exposes the intermediate state where the list
has already changed and the old item has a temporary root.
`GraphListAPI` proves the four contracts by specializing a shared
realizable worker. This implementation defers item collection and
has live reserves for bad indices and growth errors. A configurable
decision on the requested size models capacity refusal. The general
API contracts still allow other failure and release effects.

## Composed proofs

`GraphListClient` replays the generic retain-then-set and
append-then-reverse protocols. Its more precise `keep_replaced` theorem
acquires a strong reference to the old item and duplicates the caller's
input before assignment. The old item can even outlive the list when
the receiver is private and the old item has a different identity.

`GraphListExample` checks a three-element list containing two copies of
one object. It includes an invalid replacement, two successive
self-assignments, and a deeply negative insertion clipped to the front.
The example caps capacity at four. A subsequent append needs five
slots and fails with a different reserve from the index error.
A separate successful append is followed by reversal and a strong read.
