# Releasing the old arguments through CPython

[The two Limited API clients](../examples/argument_swap/argument_swap.c)
take a strong reference to the current exception arguments and install
another tuple. One samples the new field before dropping the saved
reference. The other samples it afterward. The [contract
example](argument-swap.md) explains the observable difference.

[`wp_argument_swap`](../implementations/cpython/ArgumentClients.v)
links the same generated C clients to CPython 3.13.15's field accessors
and reference operations. Its instance has a clear pending indicator.
The old tuple contains one or two occurrences of a payload, with no
independent owner of that tuple or payload. The caller owns the
exception, the new tuple and a spare. During destruction of the payload
the field changes to the spare.

| Getter placement | Strong result | Final field |
| --- | --- | --- |
| Before the explicit release | New tuple | Spare |
| After the explicit release | Spare | Spare |

The postcondition accounts for the independent result root, retirement
of both the old tuple and its payload, the field pointer and the updated
physical counts. A tuple returned to the free list is logically dead
even though the memory remains allocated.

## Physical counts

The [exact witness](../implementations/cpython/ExactCounts.v) represents
an ordinary object's count as its external references, incoming graph
edges and registered roots. Each occurrence contributes separately.
The roots include a pending exception when present. Fixed objects have
a saturated low word. `exact_weaken` recovers the [ordinary count
invariant](reference-counts.md) for a live graph with positive represented
counts. The ordinary invariant also allows a previously saturated count
to stay saturated. That weaker fact alone cannot imply destruction.

[Retain and release](../implementations/cpython/ExactCountUpdate.v)
check room in the low word and the sign-bit threshold as appropriate.
[The last-drop rule](../implementations/cpython/ExactLast.v) needs zero
external references, no remaining registered occurrence, no incoming
edge and a nonfixed object. Its continuation owns the full eight-byte
count at zero plus all other represented counts. A logical occurrence
authorizes the transition to a retired object. It cannot be used to
obtain the old physical count back.

[The concrete fixture](../implementations/cpython/ArgumentDropPlan.v)
sets the external contribution to zero. It represents static class
edges by one saturated graph identity, mapped to the tuple type for
the physical tuple check. The singleton is also saturated. The payload's
actual type pointer and destructor slot are supplied separately. This
projection tracks reference traffic without asserting a physical type
mapping for every record.

## From the setter to the cache

1. [The getter and setter](../implementations/cpython/ExceptionExactFields.v)
   retain the borrowed replacement, exchange the stored edge for the
   old one, then release the old field reference. The saved getter
   reference prevents this internal drop from retiring the old tuple.
2. [The client's explicit release](../implementations/cpython/TupleDropDispatch.v)
   uses `Py_DecRef`, `Py_XDECREF`, the [checked sign-bit
   specialization](reference-counts.md) of the decrement path,
   `_Py_Dealloc` with tracing disabled, and the tuple's destructor slot.
   [Detaching the tuple](../implementations/cpython/TupleDetach.v)
   transfers every slot to a temporary root without writing any element
   count.
3. [The destructor](../implementations/cpython/TupleDropCache.v)
   untracks the tuple and releases the slots in reverse order.
   [The two-slot run](../implementations/cpython/ArgumentDropQueue.v)
   first decrements the shared payload from two to one. Both runs reach
   the same last drop, with the new field visible and the old tuple
   absent from the live heap.
4. [Payload dispatch](../implementations/cpython/ArgumentPayload.v)
   reads the payload's type and calls its destructor. The
   `payload_destructor` premise supplies that type-specific code's
   behavior, including the reentrant update, payload retirement and
   resources returned to its caller. It receives the reduced thread
   budget and unlinked GC chain. A destructor that resurrects the object
   or leaves another field value requires a different premise.
5. [The return path](../implementations/cpython/ArgumentRelease.v)
   checks the free-list state **after** the callback. The proof permits
   any previous head and any occupancy below 2,000 at that point.
   The returned bucket grows by one, the old tuple becomes its head
   and the block stores the previous head.

The reusable [small-tuple path](cpython-tuple.md) requires an exact
tuple with 1–20 slots, the appropriate GC predecessor and successor,
an initial remaining C recursion budget above 50, and no queued
deallocation on the checked return. Its theorem assumes the
corresponding thread, interpreter, function-table and heap resources.
The example specializes this path to one or two slots. Cache exhaustion,
deferred destruction, active tracing and arbitrary finalizers remain
separate cases.

## Reentry through the Limited API

[`wp_replace_args`](../implementations/cpython/ArgumentCallback.v)
checks all five calls of the generated `client_replace_args` callback.
It receives borrowed pointers to the exception and spare tuple.
The payload has one temporary root, and the early client additionally
holds the already sampled result. The callback reads and saves the
installed tuple, copies the spare, installs that copy, drops the copy
and then drops its saved reference. [The count
checks](../implementations/cpython/ArgumentCallbackPlan.v) justify
every increment and quiet decrement in both orders. The postcondition
keeps the same roots, with the exception field pointing to the spare.

The call spelled `Py_NewRef(value)` expands in these 3.13 Limited API
headers to the client's inline `_Py_NewRef` and `Py_INCREF`. [The header
proof](../theories/CAPI/InlineReference.v) joins those generated
bodies to the ABI-only import `_Py_IncRef`. [The implementation
proof](../implementations/cpython/LimitedRetain.v) follows that export
into CPython's own increment routine. Parenthesizing the name as
`(Py_NewRef)(value)` instead selects the public export directly.

[The native tests](../examples/argument_swap/check_argument_swap.py)
run the same scenarios with a Python finalizer assigning the field
directly and with that finalizer calling the Limited API callback.
They check both tuple lengths, both getter placements and whether a
retained tuple delays the replacement.

## Running the destructor and finalizer

[`wp_argument_swap_payload`](../implementations/cpython/ArgumentPayloadClients.v)
discharges the `payload_destructor` premise for a
[CPython-specific C type](../implementations/cpython/argument_payload.c).
Its three fields hold strong references to the owner exception,
the target tuple and the spare tuple. The same generated
`client_replace_args` runs as the body of its `tp_finalize` callback.
This theorem checks the entire path through the outer client with
the actual C destructor and finalizer for this type.

* [The generated destructor](../implementations/cpython/ArgumentPayloadDealloc.v)
  calls CPython's `PyObject_CallFinalizerFromDealloc`. At count zero,
  CPython temporarily sets the count to one. Its
  [finalizer dispatch](../implementations/cpython/FinalizerDispatch.v)
  reads `tp_finalize` and checks the type flags. The fixture is untracked
  and has no GC header. Dispatch therefore skips reading or marking any
  finalized bit. The proof retains a writable `ob_type` word for the
  eventual free.
* [The exact-count rule](../implementations/cpython/ExactFinalizer.v)
  lets the callback change the heap and roots. In
  [this run](../implementations/cpython/ArgumentPayloadFinalize.v),
  it installs the spare without retaining the payload. The graph after
  reentry has no incoming payload edge and no other payload root. The
  temporary count goes from one back to zero and CPython returns zero.
* [Retirement](../implementations/cpython/ExactMembers.v) transfers the
  payload's outgoing references to temporary roots. The static class
  stays saturated. [Three `Py_DecRef`
  calls](../implementations/cpython/ArgumentPayloadRelease.v) release
  owner, target and spare in that order. The caller's references
  protect all three objects, in either getter ordering.
* [The free proof](../implementations/cpython/ArgumentPayloadFree.v)
  reassembles the full 40 bytes and consumes the object-domain allocation
  ticket. `wp_argument_swap_raw` specializes the allocator service to
  CPython's `PyObject_Free` dispatch and `_PyMem_RawFree`, given a fixed
  table for that backend and a C library free contract. This corresponds
  to selecting `PYTHONMALLOC=malloc`. The default small-object allocator
  still needs its own implementation proof.
* [The nested client](../implementations/cpython/ArgumentPayloadCache.v)
  preserves the selected cache bucket, the GC tail, the disabled tracer
  and the destructor slots. The enclosing tuple destructor can now push
  the old tuple onto the free list.

The no-resurrection result uses the specific callback and initial graph.
[`wp_payload_resurrected`](../implementations/cpython/ArgumentPayloadKeep.v)
covers a separate branch. If another callback returns a graph with
at least one additional reference and the represented temporary count
fits the signed guard, CPython removes just the temporary occurrence
and returns a negative status. The generated destructor takes its
early return without releasing any member or freeing the block.

### Scope of the fixture

The [generator](../scripts/generate-cpython-payload) projects the
header declarations and keeps the two function bodies intact. It checks
the native layout, signatures and compiled object bytes against the
projection on pinned CPython. The full-header fixture is separate from
the Limited API client and does not contribute to Stable ABI coverage.

The [native driver](../implementations/cpython/argument_payload_check.inc)
makes a short-lived cycle from owner through old tuple and payload back
to owner. The client **must break this cycle before the last release**.
The driver resets the field on exit, including failed checks. An
untracked payload with an escaping cycle would leak. The fixture only
uses the exact objects and callbacks shown here. It is unsuitable as a
container for arbitrary Python references.

Run `bash scripts/check-cpython-payload` to test both multiplicities and
both getter placements in the default environment, in Python development
mode with the C locale and with the raw allocator. Each run also tests a
second native finalizer that saves one reference exactly once. The first
release keeps all three members alive. Releasing the saved reference
invokes the non-GC finalizer a second time and frees the payload.
The setup, this alternative native slot and process teardown are outside
the generated proof. The linked theorem starts from the installed
object graph, the indicated allocation ticket and the corresponding
CPython memory and function-table resources.

## Starting from the count words

[`wp_argument_fixture`](../implementations/cpython/ArgumentFixture.v)
starts with the caller's physical resources. It allocates
[the logical graph and roots](../implementations/cpython/ArgumentLedger.v)
internally. [The finite count tables](../implementations/cpython/ArgumentSnapshots.v)
are checked against the graph, with [one row per live
object](../implementations/cpython/ExactDisplay.v). The physical post
retains every caller root and the separate returned reference.

| Count | At entry | Early result held | Late result held | After dropping result |
| --- | ---: | ---: | ---: | ---: |
| Owner | 2 | 1 | 1 | 1 |
| Old tuple | 1 | retired | retired | retired |
| Payload | 1 or 2 | retired | retired | retired |
| Target | 2 | 2 | 1 | 1 |
| Spare | 3 | 3 | 4 | 3 |

The spare has an independent edge from the owner throughout. The two
other tuple elements each keep a count of one and the two static
identities stay saturated. `wp_fixture_drop` checks a caller's subsequent
`Py_DecRef` on the returned value. Both paths then agree on the field,
graph, roots and count table.
