# Exception field clients

The [field contracts](../theories/CAPI/ExceptionFields.v) use the same
exception identities as pending and handled exceptions. The caller supplies
evidence that an object is an initialized exception instance or, for
`PyExceptionClass_Name`, an exception class. Field access reads the stored
values directly, bypassing Python property overrides.

| C operation | Ownership and result |
| --- | --- |
| `PyException_GetArgs` | Returns a strong reference to the stored arguments. |
| `PyException_GetCause`, `PyException_GetContext`, `PyException_GetTraceback` | Return a strong reference when present. An absent field gives C `NULL` and preserves the pending indicator. |
| `PyException_SetCause`, `PyException_SetContext` | Consume the supplied reference. Passing C `NULL` clears the field. Setting the cause also suppresses implicit context display. |
| `PyException_SetArgs`, `PyException_SetTraceback` | Retain a supplied object without consuming the caller's reference. Pass Python `None` to clear a traceback. Passing C `NULL` requests deletion and fails. |
| `PyExceptionClass_Name` | Lends fractional read access to the terminated type name. Returning the loan recovers the runtime resource for further calls. |

[The generic Iris protocol](../theories/Iris/ExceptionFields.v) separates
a borrowed argument from an optional reference consumed by a setter.
Its transfer lemma works for either link as source or destination.
The Caesium binding also proves the original traceback status contract
equivalent to the logical effect.

The [context-to-cause client](../examples/fields/fields.c) transfers the
getter result directly into the setter. An old cause can run a finalizer
when dropped, and that finalizer can change the cause again. The
[proof](../examples/fields/Proof.v) establishes the precise field value on
return when the old cause was absent. In the general case
[the store rule](../theories/Runtime/ExceptionFields.v) describes the value
visible just before releasing the old reference.

## Holding the getter result across a clear

`client_clear_context` reads the context, clears the field with C
`NULL`, then calls `Py_DecRef` on the saved result. In CPython 3.13.15
`Objects/object.c` implements `Py_DecRef` with `Py_XDECREF`, so this last
call also accepts a missing context.

When the context exists, [the cleanup relation](../theories/Runtime/LinkCleanup.v)
distinguishes the setter releasing its old edge from the caller releasing
the getter reference. The [Iris proof](../theories/Iris/LinkCleanup.v)
keeps the latter across the entire setter call. Neither phase assumes
callbacks leave the field alone. The native test makes the final release
install another context, so the outer call returns with a nonempty field.

`client_protected_clear` saves the raised exception, runs the first
client with a clear indicator, then restores exactly the saved reference.
The [one-call restoration rule](../theories/Iris/SavedIndicator.v) uses
the fact that the body also exits with a clear indicator. This avoids
needing any condition on how the runtime would release a displaced
exception. The [shared stack proof](../examples/fields/Protect.v)
preserves either encoding of a null pointer when the saved value is
stored and reloaded. The tests cover an empty slot, a pending exception
that is also the context, and reentry during the protected call.

## Tracking a field in the object graph

[The shared slot rules](../theories/Iris/ExceptionSlot.v) apply to a
chosen field of an initialized exception. All four getters can issue
a new reference. Direct transfers apply to the two stealing setters
for cause and context. The runtime must establish `commit` for the
chosen field. Installing a cause sets the suppression bit before any
release, even when clearing the cause. Installing a context preserves
that bit at commit. A callback can change either again.

The [counted ABI rules](../theories/CAPI/ExceptionSlot.v) and
[generated wrapper proofs](../examples/fields/SlotAccess.v) use an
ordinary multiset of references plus one separate occurrence for
any pending exception. Feeding a link getter directly into its setter
balances the ordinary ledger. Reading after a write observes the
field after any old-value finalizer, assuming the receiver is still an
initialized exception.

The [traceback setter](../theories/CAPI/TraceSlot.v) borrows a non-null
input and preserves the receiver and input occurrences on both exits.
A rejected assignment gains a separate pending exception. The focused
rule permits separate receiver and input permissions. A view recognizing
only the selected receiver also admits a projection to the original
two-argument contract with the same ownership predicate for both.
The following context examples specialize the shared rules.

### Tracking one context slot

The [context model](../theories/Runtime/ContextEdge.v) uses the
receiver's class, kind, attributes and all its other strong edges as a
baseline. Its optional context contributes one additional edge. The
caller supplies the baseline, including any retained arguments,
traceback or cause. For a C null context there is no additional edge.
A pointer to the Python `None` object carries an ordinary reference.

[The graph update](../theories/Iris/ContextEdge.v) separates ownership
of the receiver's record from other record permissions. A successful
non-null read acquires another root while leaving the edge intact.
An exchange consumes the incoming root, updates the field and turns the
old edge into a temporary root for the release callback. No user code
runs between the two edge updates. The new edge is visible before the
old root is released, as in the `Py_XSETREF` in
`Objects/exceptions.c` for CPython 3.13.15.

[RegisteredContext](../theories/Iris/RegisteredContext.v) couples the
exchange to an exact ordinary root multiset and the independent pending
exception. The [ledger proof](../theories/Iris/RegisteredRoots.v)
requires two occurrences if the value offered to the setter is also
pending. Supplying an object as its own context likewise requires a
separate reference for the transfer. A self edge keeps a raw count
positive but an isolated, unrooted self cycle is a tracing candidate.

The [Iris implementation](../theories/Iris/ContextField.v) derives the
shared getter and setter contracts. The caller supplies a field model
that identifies the receiver, a write that commits the new context while
preserving other fields, and a release operation. A release may reenter
and replace the context again. It must restore the outstanding roots
and pending indicator, with the record matching its final world.

[The counted C rules](../theories/CAPI/ContextField.v) also expose
physical storage and per-reference resources. The projection to the
public contracts hides the ledger. A concrete runtime still has to
justify its field access, reference operations and any release callbacks.
The abstract edge transfer alone provides no access to C memory.

### Counted callers and finalizer reentry

[The counted client proofs](../examples/fields/Counted.v) lift the
physical rules through the generated `client_context` and
`client_set_context` wrappers. Feeding the getter result into the setter
returns the ordinary ledger to its starting count. In the opposite
order, the getter reads the field in the world left by the setter and
its callbacks. The receiver must still be an eligible instance then.

[The native checks](../examples/fields/check_fields.py) install a
replacement while that same exception is pending. During the old
context's finalization, a nested getter observes the new context and
a nested setter clears it. The outer call returns with a clear context
and the original pending exception. The tests also exercise
self-assignment, a self cycle and a traceback frame that points back to
the receiver. A getter reference keeps that last cycle alive across
collection until the caller releases it.

### A finalizer with a saved exception

The [bounded finalizer](../theories/Runtime/ContextActions.v) runs when
the displaced exception is the designated hook and loses its last
strong reference. The check uses the graph **after** publishing the new
context. An incoming edge, a remaining caller reference or the pending
indicator prevents this immediate call. In particular, assigning a
getter result back to the same field leaves an edge to its target.

[RegisteredPut](../theories/Iris/RegisteredPut.v) proves the transfer
underlying `PyErr_SetRaisedException`. The previous indicator becomes an
ordinary reference while the inserted one goes into the indicator.
The release of the old exception then sees the new indicator. Restoring
into a clear indicator after [taking](../theories/Iris/RegisteredTake.v)
the previous exception needs no callback.

In CPython 3.13.15, `slot_tp_finalize` in `Objects/typeobject.c` takes
the raised exception before looking up and calling `__del__`, then
puts it back. The [save and restore rule](../theories/Iris/ContextRelease.v)
allows the callback to alter the graph between these transfers.
The [body](../theories/Iris/ContextActions.v) runs the getter, records its
result with a clear indicator, clears the field, and releases the getter
reference. Clearing releases a different occurrence of the same object.
The outer release happens after restoration.

The [dispatch proof](../theories/Iris/ContextHook.v) supplies an exact
ledger and history, proves the public field specifications after hiding
the ledger, and realizes the bindings as Iris updates. This is a model
of a single successful finalizer, with quiet nested drops. A raising
finalizer would have to report or handle its error before restoring.
Resurrection, other nested finalizers and physical deallocation remain
outside this profile. Tracing can retire unreachable records separately.

### What remains live

[Two finite heaps](../theories/Runtime/ContextCases.v) exercise the
counted model. [Their Iris proofs](../theories/Iris/ContextCases.v)
allocate the records and roots from scratch.

* In the reentrant case the caller, the indicator and the incoming
  argument own three independent occurrences of the replacement.
  [The reference rules](../theories/Iris/RegisteredAlias.v) derive the
  two additional occurrences from the caller's first reference. The
  finalizer runs on the displaced exception. After it returns, the
  outer getter finds an empty context. The caller and the indicator
  retain the replacement, and a sweep retires the displaced exception.
* In the cycle case an exception points to its context, which owns a
  traceback. That traceback reaches a frame that refers to the first
  exception. [The getter and collection proof](../theories/Iris/GetterSweep.v)
  keeps the getter reference across a sweep after releasing the caller's
  receiver. All four records remain live. Releasing the getter still
  leaves a positive count from the cycle. A second tracing sweep retires
  all four records and keeps a separately rooted singleton.

The sweeps use the logical tracing collector. The cycle example assumes
that neither the releases nor collection callbacks change these records.

### From context to cause

`client_context_to_cause` passes the getter result directly into
`PyException_SetCause`. The [counted client](../examples/fields/Cause.v)
starts and ends with the same caller roots. A present context contributes
one temporary root that the setter takes. An absent context contributes
none. The argument to the setter is the original C return value.

The [cause profile](../theories/Runtime/CauseActions.v) lets the old
cause reenter. Publishing the cause sets `__suppress_context__` even
when the value is null. The callback can read the new cause and clear it
again. In this profile the context stays fixed and the callback does not
independently reset the flag. A single owner record backs both links.
The [baseline getter](../theories/Iris/BaselineSlot.v) obtains its
temporary root through the fixed edge while the [setter and release
proof](../theories/Iris/CauseActions.v) updates the mutable one.

In [the finite example](../theories/Runtime/CauseCases.v) the new cause
aliases both the context and the pending exception. The finalizer sees
the new cause and the flag, then clears just the cause. [The Iris
proof](../theories/Iris/CauseCases.v) drops the two external references
and shows that the context still keeps the target alive. It also checks
repeated transfer when both links already agree. The [native
regression](../examples/fields/check_fields.py) observes the flag inside
the finalizer and checks the reference counts after each link is cleared.
The graph proof uses the modeled callback and assumes the counted
services when applying the generated client.

### Borrowing a traceback

In CPython 3.13.15, `Objects/exceptions.c` implements
`PyException_SetTraceback` by calling `BaseException_set_tb`.
[The classifier](../theories/Runtime/TraceAssignment.v) checks for
C `NULL`, a traceback and Python `None` in that order. Each branch
agrees with the original `set_trace` relation, assuming the traceback
test is accurate and Python `None` is never a traceback.

* A traceback is retained before replacing the edge. Even when both
  values coincide, the caller keeps its own occurrence.
* Python `None` clears the edge. The caller keeps the singleton.
* C `NULL` requests deletion. Any other non-traceback value has the
  wrong type. Each rejection leaves a separate indicator reference.

[The Iris setter](../theories/Iris/TraceAssignment.v) uses a shared
[retain and exchange rule](../theories/Iris/BorrowedSlot.v). It returns
the input permission and the exact ordinary ledger on both exits.
The release service can reenter. The native test uses a finalizer held
by the old traceback's frame to see the newly installed traceback and
clear it before the outer setter returns. The diagnostic service can
also run callbacks and selects the actual exception on failure.

[The finite example](../theories/Runtime/TraceCases.v) uses quiet
releases and [two reserved diagnostic objects](../theories/Iris/TraceDiagnostic.v).
It models successful reporting of both errors. [The proof](../theories/Iris/TraceCases.v)
reinstalls the same traceback, rejects deletion and a wrong type,
recovers after each error and clears with Python `None`. A first
sweep preserves the caller's traceback and the frame. After releasing
the caller's reference the next sweep retires both. This example
abstracts the allocation and formatting of the diagnostic objects.

### When frame cleanup reenters

Releasing an exception's old traceback can release its frame, which can
drop the last reference to a local variable. [The checked release
path](../theories/Runtime/ReleasePath.v) follows specific occurrences of
strong edges. Each step checks for competing roots and incoming edges,
including a duplicate edge in the same record. The [Iris
transition](../theories/Iris/ReleasePath.v) moves the selected edge to a
temporary root before dropping the parent. It preserves all records
reachable through the remaining roots. Actual collection happens later.

[Two executions](../theories/Runtime/TraceFinalizer.v) differ by a
single caller root for the old frame. Without that root the payload's
finalizer runs during `PyException_SetTraceback`. It reads the new
traceback, clears the field, then releases the reference from the getter.
With the extra root the setter returns while the new traceback is still
installed. The same finalizer runs only when the caller drops the frame.

[The proof](../theories/Iris/TraceFinalizer.v) checks each graph update,
the callback and the final sweep. Both executions preserve the caller's
input and retire the old traceback, frame and payload. This is a finite
model of the relevant strong edges. It assumes synchronous disposal and
this callback, without asserting a general frame deallocator or cyclic
collector implementation. The native test holds `tb_frame` in one
execution and checks both return states and callback timings.

### Borrowing an argument tuple

In `Objects/exceptions.c`, `PyException_SetArgs` increments its non-null
input before replacing the old arguments. [The Iris rule](../theories/Iris/ArgsSlot.v)
uses the same borrowed exchange as traceback assignment, with an
explicit predicate for admitted inputs. Our examples use initialized
exceptions and tuples. The setter does not check whether its input is a
tuple or convert it into one. Subsequent exception operations may require
tuple storage.

[The counted ABI contract](../theories/CAPI/ArgsSlot.v) preserves both
the ordinary ledger and any pending exception. [The two generated client
calls](../examples/fields/Args.v) then read a fresh reference to the
arguments in the return world while retaining the original input. The
native test uses a finalizer in the old tuple that observes the newly
installed tuple and replaces it again. A same-tuple assignment and a
getter followed by release each preserve the surviving tuple's count.

### A finalizer inside the old argument tuple

In CPython 3.13.15, `tupledealloc` in `Objects/tupleobject.c` drops
items from the last index to the first. [The tuple rule](../theories/Runtime/TupleRelease.v)
requires a live tuple without other instance storage and excludes
competing roots and incoming edges. [The Iris update](../theories/Iris/TupleRelease.v)
moves every tuple occurrence to a separate temporary root, ordered
for release. Logical retirement means the tuple can no longer be used
through the graph. It does not assert when storage is recycled or model
free lists, static class counts or deferred physical deallocation.

[The example](../theories/Runtime/ArgsFinalizer.v) stores one or two
references to the same object in the old argument tuple. [The teardown
proof](../theories/Iris/ArgsTeardown.v) accounts for the first decrement
in the duplicated case. Only the final occurrence can run the callback.
If the caller saved the old tuple with `PyException_GetArgs`, the setter
instead returns with the incoming tuple still in the field. The callback
runs when the caller releases the saved getter reference.

[The callback](../theories/Iris/ArgsFinalizer.v) reads the newly installed
tuple, borrows a spare tuple through another strong edge on the owner,
installs the spare via the borrowed setter and releases its temporaries.
The [full graph rule](../theories/Iris/RegisteredHeap.v) tracks the
ledger and every live record while the owner changes. In all four runs
the caller's next getter after cleanup obtains a fresh reference to the
spare. The proof uses the specified finalizer and synchronous release
profile. The native test checks both callback timing and reference counts.

## Unicode exceptions

The [Unicode error rules](../theories/Runtime/UnicodeErrors.v) cover all
24 public decode, encode and translate error functions on the target.
The `object` field is a byte sequence for decoding and Unicode text for
encoding or translation. Deleting a field or assigning an object with the
wrong type can make subsequent getters fail.

[The Unicode error contracts](../theories/Iris/UnicodeErrors.v) use a
single output-cell protocol for position reads. The generic invalid-input
and set-then-get lemmas are applied to the existing C status contract
through an equivalence with the shared `Py_ssize_t` cell.

The position setters store signed `Py_ssize_t` values verbatim. The getters
clip positions independently to the current input. For an input of positive
length *n*, start lies in [0, *n* − 1] and end lies in [1, *n*]. On empty
input, start is −1 and end is 0. Both cases return status 0. If checking
the input object fails, status is −1 and the output slot keeps its previous
contents. The [round-trip proofs](../examples/unicode_errors/Proof.v) and
[native tests](../examples/unicode_errors/check_unicode_errors.py) cover
these distinctions.

`PyUnicodeDecodeError_Create` takes terminated UTF-8 encoding and reason
strings and a separately sized byte buffer, including any embedded NULs.
The constructor rule links all five original arguments to the initialized
fields. Later position updates preserve the original argument tuple.
`SetReason` decodes the new UTF-8 reason before replacing the old field
and allows re-entry when dropping the old value. A [codec error
handler](codecs.md) may supply replacements for malformed input and
change the policy used for a later argument.
