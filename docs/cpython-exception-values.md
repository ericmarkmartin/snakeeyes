# CPython exception values

The [exception field extraction](cpython-exception-fields.md) supplies
the accessor bodies and checks the 72-byte receiver layout. The
registered heap represents one writable edge on an exception owner.
Other fields belong to its fixed baseline record. `ExceptionSlotState`
combines the logical edge with the concrete pointer, the registered
roots, the pending exception and both halves of every live count.

`ExceptionSlotRead` covers the writable slot and a second field
belonging to the same owner. A read of either field leaves the row
intact. The old field is still an edge, and the getter has added a
distinct root for each non-null result.
`ExceptionSlotDrop` hands the committed row to a deallocator on the
last mortal drop. `ExceptionSlotGuard` rules out that path when
another incoming edge, ordinary root, indicator reference or external
reference survives. `ExceptionSlotEffect` lets a model record a release
event even when no finalizer ran.

## Copying context to cause

The C client `client_context_to_cause` passes the result of
`PyException_GetContext` straight to `PyException_SetCause`.
`ExceptionCauseState` requires a separate context pointer and, when
non-null, an occurrence in the baseline record's extra edges. The
context and cause can alias each other, a pending exception or the
owner itself. Reading the context increments the referent's count even
when it already has an edge from the cause.

`ExceptionSuppression` and `ExceptionCauseAssign` execute the setter.
It writes one to the suppression byte at offset 64, saves the previous
cause, stores the new pointer at offset 56 and calls `Py_XDECREF` on
the saved pointer. A null new pointer still sets the flag. The
implementation proof retains the raw nullable value returned by the
getter, so no ABI assumption about which representation of zero
crosses the call is needed.

`ExceptionCauseWrite.wp_cause_commit` transfers the getter root to the
cause slot and the displaced edge to the local variable before the
release. `ExceptionCauseApi` derives the public getter and setter
specifications for the generated forwarding clients.
`ExceptionCauseCopy.wp_cause_transfer` needs a finalizer obligation
only for this particular displaced occurrence. A callback can inspect
the new pointer and the enabled suppression flag before changing either.
As for context, the callback must return a world expressible by the
fixed pool.

`ExceptionCauseActions.wp_cause_repeat` proves two consecutive copies
starting with an empty cause, using the actual accessor, increment,
exchange and decrement bodies. The first copy establishes the
initial cause edge. During the second copy the new edge protects the
old referent through the drop. The caller ends with the same ordinary
roots and pending exception it supplied. The final history records
both installations and, for a non-null context, the release. This
theorem needs no callback or destructor premise.

## Reading and replacing arguments

`ExceptionSlotPointer` specializes the registered row to a single
pointer. Its retaining rule separates the caller's original root
from the new occurrence created by the setter. The same rule works
if a previous value has already been loaded into a local temporary.

`ExceptionArgsWrite` proves `PyException_SetArgs` through the real
`Py_INCREF` and `Py_XSETREF`. The input must be non-null. The C body
does not check that it is a tuple. A use that depends on that fact
must supply the argument's type independently.
`ExceptionArgsApi.wp_args_read_back` links the setter and getter
wrappers. The getter returns a new reference to the value present
after any old-argument cleanup, even if that cleanup replaced the
arguments again.

`ExceptionArgsAlias.wp_args_alias` follows the generated argument
getter, the generated setter with its result, and `Py_DecRef` on that
same result. The two increments belong to the getter and setter
respectively. Both releases are protected by the installed edge.
The proof restores the original field and exact logical ledger
without a destructor premise. At saturation the physical count can
remain immortal.

## Exception class names

`ExceptionClassName` reads `tp_name` at offset 24 from the type
object. The release build assumes a valid class at entry.
`ExceptionClassPool.wp_names` proves the public contract for the
generated name client from a finite table of class pointers and
fractional C strings. The field loan carries its terminating zero and
rules out embedded zeros. Returning the bytes restores the runtime.
The table describes bytes supplied by the implementation. This
argument does not model how class creation allocated or populated
those strings.

## Assigning a traceback

`ExceptionTraceApi.wp_PyException_SetTraceback` starts with a clear
indicator and a nullable borrowed argument. It proves the projection
to [TraceSlot.writing](../theories/CAPI/TraceSlot.v) through the
extracted setter, its internal cast and `BaseException_set_tb`.
`wp_client_get_trace` and `wp_client_set_trace` cover the corresponding
generated clients.

The proof distinguishes four cases.

* C NULL tries to delete the descriptor. CPython reports
  `__traceback__ may not be deleted` and returns −1.
* An exact traceback is accepted. CPython saves the old field, obtains
  a new reference to the input, installs it and releases the saved field
  through `Py_XDECREF`.
* Python `None` clears the field. If it was empty the bytes stay
  unchanged. Otherwise the setter writes NULL and calls `Py_DECREF`
  on the non-null old target. Both successful assignments return zero.
* A different object reports
  `__traceback__ must be a traceback or None` and returns −1.

`ExceptionTraceProfile` relates the graph classes to the caller's
traceback test. It requires live identities for the traceback type and
the `None` singleton, and distinct numeric addresses for distinct live
objects. The address table alone gives injectivity of full Caesium
locations. The implementation compares their address components.
`HeaderTests` lends the class fields to `Py_IS_TYPE` and `Py_TYPE`.
`ExceptionTraceDispatch` returns all loans before entering the selected
branch, including when the input is also the previous target.

For accepted assignments, `ExceptionTraceCounts` and
`ExceptionTraceZero` run the count helpers. The caller keeps its input
reference. The registered edge changes before cleanup can reenter.
The model must permit the commit and any quiet release, and supply
the last-drop continuation if the old traceback can die.

For either rejection, `ExceptionTraceDiagnostic` borrows the
`PyExc_TypeError` global and the chosen literal. The proof reaches
`PyErr_SetString`, the thread lookup, `_PyErr_SetString` and
`PyUnicode_FromString`. It assumes a length service, the selected
UTF-8 decoding step, the temporary object test, error installation and
temporary release. The diagnostic model must cover failures while
building the message. The one-call theorem requires only the services
for the selected branch.

## Restoring the current traceback

`ExceptionTraceAlias.wp_trace_alias` fetches the installed traceback,
passes that result to the setter and drops the getter reference.
`ExceptionTraceRestore.wp_trace_restore` additionally clears the
field with Python `None` before the store. A second getter then
observes NULL while the original getter root keeps the traceback alive.
After reinstallation, the edge protects the final `Py_DecRef`.
Both proofs run the generated forwarding clients and CPython bodies.
They restore the original field and logical ledger without a decoder,
diagnostic or destructor premise.

The [native check](../examples/fields/check_fields.py) retains only
the raw getter address during this sequence. A weak reference to an
object in the traceback's frame stays live across the clear and dies
after the final cleanup.
