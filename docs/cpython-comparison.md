# Rich comparisons in CPython

`RichClients.wp_dispatched_comparisons` links the two generated C clients
in [examples/calls](../examples/calls) to `PyObject_RichCompare` and
`PyObject_RichCompareBool`, including `do_richcompare` in the pinned
`Objects/object.c`. It gives each client its
[`CAPI.Calls.comparison_spec`](../theories/CAPI/Calls.v) for all six
comparison opcodes.

## The two public entry points

`RichCompareBool.wp_PyObject_RichCompareBool` first compares the live
addresses. For the same object, equality returns 1 and inequality returns 0
without calling any slot. Other cases call `PyObject_RichCompare`. An
exception returns -1 immediately. For an exact bool, the result is the
address comparison with `Py_True`. Other results go through
`PyObject_IsTrue`. The code stores the truth status before releasing
the temporary result. The release may change the world and must preserve
a pending truth exception. `CompareClients.wp_cb_is_true` can supply the
truth call with the existing CPython dispatcher proof.

`RichCompare.wp_PyObject_RichCompare` gets the current thread and checks
both input pointers. The contract requires live objects, excluding the
bad-internal-call path. The recursion check receives the literal
`" in comparison"`. A failed entry returns NULL. A successful entry
provides an inner runtime resource and a token that the matching leave
consumes. This permits a smaller physical recursion budget during the
operation. The body saves the result of `do_richcompare`, leaves on
both success and failure, then returns the saved bytes. The wrapper
permits either supported encoding of a null pointer.

## Slot ordering and callbacks

`RichDispatch.wp_do_richcompare` discharges the internal call in that
wrapper. The [abstract comparison](../theories/Runtime/Comparison.v)
uses an ordered list of two attempts. The implementation also has an
early probe for the right hand slot.

* A strict subtype on the right gets the first attempt only if its
  `tp_richcompare` is present. The proof handles the short circuit on
  equal classes. `RichHierarchy.rich_class_entries` can supply
  `PyType_IsSubtype` using the verified MRO and base chain routines.
* A reverse call swaps the two operands and reads `_Py_SwappedOp[op]`.
  The early call sets `checked_reverse_op`, which prevents a second
  reverse call even when the first one declines.
* A null callback result propagates with its exception. Any ordinary
  value, including Python `None`, returns immediately. A strong
  `NotImplemented` result is consumed before the next probe.
* Each probe reads the class and slot in its current world, returning
  the field borrows before calling the function. If a subtype initially
  has no slot, a forward callback can install one, decline, and let the
  last probe find it. The ordering decision stays fixed throughout.
* Once both operands decline, equality and inequality compare object
  addresses and retain the selected bool via `_Py_NewRef`. Ordering
  operations instead load `PyExc_TypeError`, `opstrings[op]` and both
  `tp_name` fields, call the error formatter and return NULL.

[`RichModel.rich_agreement`](../implementations/cpython/RichModel.v)
states two pure obligations. The model's reverse preference must match
the priority and slot tests. Each single attempt, composed from a slot
call and possible release of `NotImplemented`, must be admitted by the
model's `try_compare`. A missing slot gives a pure decline. The callback
contract returns an object or an exception with its post-call world.
The caller handles the interpretation of that object.

## Heap and linking obligations

`CompareCounts` and `RichCounts` instantiate the identity and singleton
checks with the established count representation. Two roots may denote
one object. Distinct live objects have separate addresses because their
upper header words are exclusive. The bool fallback can use the extracted
`_Py_NewRef` and `Py_INCREF` bodies. The two release sites can use
`Py_DECREF` with the checked immortal-bit specialization and a contract
for deallocation. These results inherit the projection and lifetime
assumptions in [reference counts](reference-counts.md).

`RichHierarchy.counted_rd_classes` obtains class liveness from the
closed object graph. It still requires correspondence of the class
addresses, access to the physical `ob_type` and `tp_richcompare` fields
and the selected slot address. The remaining linker supplies the current
thread, recursion helpers, globals, type hierarchy, callback and
formatter resources. The abstract cleanup relation must include truth
followed by release. For the method comparison model,
`CompareClients.method_cb_cleanup` proves this by definition.

`CompareSearch.wp_comparing_search` composes the comparison entry points
with [iterator acquisition and search](cpython-search.md). One decrement
entry handles both the comparison result and the iteration item, in
that order. `RichClients.rich_implementation_entries` supplies the
comparison premise including the slot dispatcher.

## Translation boundary

The `compare` and `richdispatch` modes of
[`generate-cpython-runtime`](../scripts/generate-cpython-runtime) check
the ABI, function declarations, opcodes, projected field offsets and
the exact two table initializers. The caller supplies their memory.
The extractor names string literals and removes one disabled assertion.
RefinedC warns about possible ordering effects in the priority guard.
The class accessor and exact-type proofs restore their inputs and
perform only reads.

RefinedC rejects assignments nested inside conditions. For precisely
three slot loads the generator moves the assignment to a statement
inside the same short-circuit guard, followed by the original null
test. It also adapts one variadic `_PyErr_Format` call to a named
fixed-arity external call. Both changes require identical native object
bytes with the static dispatcher kept reachable. The generated
`RichDispatchCode.v` includes the preprocessed source in a comment for
review. The Rocq proof concerns the translated forms. The native
comparisons are regression checks on the pinned build. The formatter
contract covers that one call shape and leaves variadic semantics and
formatting internals open.
