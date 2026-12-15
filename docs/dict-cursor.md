# Dictionary cursors over the object graph

`Runtime/GraphCursor.v` reads `PyDict_Next` from a dictionary's current cells.
A deleted entry occupies a position. A split table can use its dense
insertion order. The dictionary owns edges to each resident key and value.
A successful read proves that both identities are live in this world.

`Iris/CursorState.v` represents positions and optional outputs in one
namespace of exclusive cells. Each active slot has a separate owner.
An omitted output needs no storage. A present output may contain an old
identity for which the caller has no live reference. On exhaustion both
output cells and the position keep their old contents. The exception
indicator stays unchanged on either branch.

`Iris/CursorEntry.v` proves the shared `walk_spec` from a query returning a
logical pair. `Iris/GraphCursor.v` implements the query over the authoritative
dictionary and proves that the binding can be executed as an Iris update.
The corresponding C instance uses the stack cells in `CAPI/DictWalk.v`.
The logical implementation models the operation at the API boundary.
The C proofs use this contract and do not verify CPython's search loop.

## Two clients

* `Iris/CursorCount.v` omits both output slots. The loop rank is the number
  of live pairs remaining. Any fuel greater than the physical table length
  suffices. The last call yields false, including for a dictionary containing
  only holes.
* `Iris/CursorClient.v` requests just the value and calls `Py_XNewRef` before
  another operation can invalidate the borrow. On exhaustion this client
  returns null without reading its temporary.

`Iris/CursorScenario.v` executes the two clients and dictionary mutations
from an allocated example. The first promotion returns the dictionary
itself. A replacement stores it in the next value slot. The second promotion
acquires an independent root for the same identity. Deleting that entry
leaves both promotions valid. A second deletion raises an exception, then
a fresh count, another promotion and the final unsuccessful read all
preserve it.

`examples/dict_walk/Storage.v` specializes the generated C clients. In the
identity-key dictionary implementation, `wp_replaced` proves that the next
call promotes the replacement at the same physical position. The pure
`cursor_keys` lemma generalizes the ordering guarantee to two layouts with
the same keys and holes. A callback that resizes, adds or deletes entries
must supply a new traversal argument. Equal dictionary lengths alone do
not justify resuming.

## Native checks

The Limited API regression tests recreate the self-reference and check
the reference count after deletion and each pair of releases. The native
`inspect.c` adapter keeps a `ValueError` pending inside C and verifies its
identity after the count, successful promotion and exhausted read. The
pending error also serves as the dictionary's only live value.

The signed cursor boundary tests follow `_PyDict_Next` in CPython 3.13.15
`Objects/dictobject.c`. They are implementation probes. Portable clients
start at zero and reuse only positions returned by the API.
