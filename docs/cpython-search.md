# Sequence search in CPython

`SearchApi` verifies the generated definitions of `PySequence_Count`,
`PySequence_Index`, `PySequence_Contains` and `PySequence_In` in the pinned
`Objects/abstract.c`. Count and index always iterate. Contains checks
`tp_as_sequence` and `sq_contains` before falling back to iteration.
The heap predicate relates the actual function pointer to the current
model. The proof returns the borrowed fields before either call. The
range theorem for search justifies narrowing the fallback result to
`int`. The binding accepts membership outcomes 0, 1 and -1.

The public header aliases `PySequence_In` to `PySequence_Contains`.
`SearchClients.wp_linked_sequence_in` follows the header path from C.
`SearchApi.wp_PySequence_In` verifies the separate compatibility symbol.

## Acquiring an iterator

`GetIter.wp_PyObject_GetIter` and `wp_PyObject_GetAIter` verify the
two acquisition bodies from `Objects/abstract.c` against
`CAPI.Iteration.get_iter_spec` and the routes in
[`Runtime.IteratorDispatch`](../theories/Runtime/IteratorDispatch.v).
The synchronous lookup reads `tp_iter`. Only its absence permits
`PySequence_Check` and a possible call to `PySeqIter_New`. The async
lookup checks `tp_as_async` before `am_aiter`, with no fallback.

When a slot exists, the proof restores the field borrows before the
indirect call. A null result bypasses the validation call. A non-null
result must pass `PyIter_Check` or `PyAIter_Check` in the world left by
the callback. Failure raises an exception with the invalid result's type
name. The proof follows `Py_SETREF` through saving the destination and
old reference, writing NULL and releasing the old value with the
exception pending. It preserves any finalizer effects. The successful
path can give the new reference a stronger iterator predicate.

The `getiter` mode checks the layout, callback types, API signatures
and literals. It spells out the two `PyObject *` types inferred by
each `Py_SETREF` and compares native object code. RefinedC warns about
calls inside the two validation guards. `GetIterValidate` verifies the
generated short-circuit behavior on both paths.

`TypeError.wp_type_error` verifies the shared static helper. It reads
`PyExc_TypeError`, calls `Py_TYPE`, loads `tp_name` and returns NULL.
The generator replaces exactly three one-name `PyErr_Format` call
sites with a fixed-signature symbol and checks an inline implementation
against the original native object code. The Iris premise supplies the
literal and name bytes and the effect of that symbol. Formatting and
variadic argument passing remain external.
`TypeErrorLinks.wp_size_type_error` supplies the helper contract used by
the length proofs. `GetIterSearch.wp_acquiring_search` uses the same
helper for acquisition and replacement of a TypeError during search.

`GetIterClients.wp_linked_getiter` connects both entries to the C clients.
`wp_cpython_invalid_iteration` and `wp_cpython_updated_iteration` use the
[method cleanup example](method-iteration.md). Releasing an invalid
result replaces the method. A retry after handling the error returns
the receiver itself. The field and callback contracts, slot checks,
sequence cursor constructor, formatter and final release remain
obligations of the linked runtime.

## The iterator loop

`IterSearchApi.wp__PySequence_IterSearch` proves the extracted helper
for count and membership. `wp_snakeeyes_iter_search` proves a separately
named specialization for all three operations, including first index.
Both establish `iter_search_spec` for `Runtime.IterSearch.iterator_search`.

* Both arguments must be live. A failed `PyObject_GetIter` goes through
  `PyErr_ExceptionMatches` with the actual `PyExc_TypeError` class.
  Only a match invokes `type_error` with the sequence-specific message.
* `IterSearchNext` calls `PyIter_Next`. On a null return it checks
  `PyErr_Occurred` to distinguish exhaustion from failure. On an item,
  `IterSearchCompare` passes the item and key to
  `PyObject_RichCompareBool` with `Py_EQ`, then releases the item before
  branching on the comparison result. The release can run finalizers
  and preserves any pending exception.
* `IterSearchDecide` proves the switch and subsequent branches against
  `Runtime.Search.decide_search`. The three operation codes rule out
  the unreachable default. Exhaustion returns the count or false, or
  issues the missing-index diagnostic. A comparison error or iterator
  error bypasses these diagnostics. `IterSearchExit` proves the calls
  with the expected exception cells and exact string bytes, the -1
  assignment and the final iterator release on every acquired exit.
* `IterSearchLoop.wps_iter_search_loop` uses guarded induction. The
  postcondition records a finite `scan` for every returning execution.
  It makes no assumption that the iterator eventually stops. The cursor
  must remain a valid iterator at each advance in the world left by
  the preceding callbacks.

## Integer representation

The `itersearch` generator mode checks the pinned C signatures, operation
codes, equality code and diagnostics. It splits the chained initialization
of two locals into stores in the same order and compares native code.
The direct extraction retains both signed increments. The count
increment has an explicit overflow check. The other signed increment
would overflow on a missed index at `PY_SSIZE_T_MAX`. Caesium requires
signed additions to fit in range even when compiling CPython with
signed wrapping enabled. The direct proof excludes the first-index
operation so this increment is unreachable.

The specialization changes only that index increment to
`++*(size_t *)&n` on the pinned target. This accesses the same eight
bytes through the corresponding unsigned type. The generator checks
the exact original guard and compares compiled code for both forms
with `-fno-strict-overflow` and with explicit `-fwrapv`. These checks
are compiler evidence for the projection. The Iris theorem concerns
the separately translated specialization.

`IterSearchCounter` proves that the unsigned addition writes the low
64 bits of the next mathematical index. Reading the local as signed
uses two's-complement decoding. The overflow flag remains set after
any number of wraps. A later match therefore signals overflow even
if the low bits again represent a small positive index. Exhaustion
still reports the missing value.

## Linking and remaining obligations

`IterSearchClients.wp_scanned_client` links a generated C client through
the public API and the internal loop. `wp_scanned_late_count` takes the
direct count and membership bodies. In the example the slot result's
finalizer inserts the key before the count. The iterator then yields
that key, its release runs, StopIteration is cleared and the iterator
is released. The client returns 1.

`IterSearchErrors` derives the report and exception-match premises from
the corresponding C API contracts. It splits the borrowed class and
message bytes from the runtime and restores the resources after each
call. `IterSearchSupport` supplies the actual `PyIter_Next` and
`PyErr_Occurred` implementations with a shared thread indicator.

`IterSearchHeap.wp_rooted_iter_search` specializes the loop to the
[reference count representation](reference-counts.md). The sequence,
key, cursor and item each have strong roots. The cursor can carry
additional evidence for slot validity. The proof opens the live
object's class and the class's `tp_iternext` field for the read. It
closes them before invoking that slot. The iterator and item releases
and the cleanup of StopIteration share the count cells, the checked
immortal-bit specialization and final deallocator. This specialization
uses the full eight-byte count access required by decrement.

The heap proof still requires the slot callback, preservation of
iterator validity, exception-class matching for StopIteration, the final
deallocator contract and the projected fields and thread state. It takes
the acquisition, rich comparison and diagnostic calls as separate
premises. The public membership slot, when present, has its own contract.
