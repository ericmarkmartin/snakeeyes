# Converting an index to a signed size

`PyNumber_AsSsize_t(item, err)` asks the item for an integer and
converts it to `Py_ssize_t`. The distinction between these operations
matters even when both can raise `OverflowError`.

In CPython 3.13.15, `Objects/abstract.c` lines 1469–1516 implement the
following order.

1. `_PyNumber_Index` acquires an integer reference. Its failure goes
   straight to the caller, including an `OverflowError` from user code.
2. `PyLong_AsSsize_t` reads the integer. A successful `-1` has a clear
   error indicator. A failed conversion leaves an exception pending.
3. The runtime checks the actual exception. It propagates an unexpected
   error, for example a failure to construct the range exception.
   A matching overflow is cleared first. Then a null `err` clips the
   integer to the signed range. With a class argument, the runtime
   formats a new exception using the current type name of the original
   item. Constructing that exception can itself fail.
4. On every path after acquisition, the runtime releases the temporary
   with the final indicator in place. Its destructor can run code.

## The staged contract

[Runtime/NumberSize.v](../theories/Runtime/NumberSize.v) uses the
existing indexed-integer model and exception filter. The policy
classifies a freshly reported exception, clears a matched error and
formats the replacement. Each effect operates on the world left by
the previous one. A model that distinguishes exception classes at
different times can include that classification in the exception
observation taken at the check.

[Iris/NumberSize.v](../theories/Iris/NumberSize.v) implements this
operation by composing bindings. It returns the two input loans on all
exits. A null class argument requires no class root. The release rule
consumes the extra root acquired for the integer, including the case
where the input itself was already an integer. A failed acquisition
has no root to release at this stage.

The [C specialization](../theories/CAPI/NumberSize.v) and
[generated client proof](../examples/conversion/NumberSize.v) recover
the result, pending indicator and world under the corresponding API
assumption. They use [KeyedRefinement.v](../theories/Iris/KeyedRefinement.v)
and [ScalarKey.v](../theories/CAPI/ScalarKey.v) for calls taking two
handles and returning a scalar.

## Reusing the simpler model

The [original rule](../theories/Runtime/Conversion.v) can represent
an implementation with a completed index effect and a separate
overflow handler. In a model where release and reporting are
observable, their order needs justification.
[NumberSizeProjection.v](../theories/Runtime/NumberSizeProjection.v)
makes this explicit. Once ordinary index outcomes including release
are covered by the original model, `projection_iff` shows that
compatibility at a receiver and world reduces to the reachable oversized
answers. For example, `transparent_projection` suffices if reporting
and clearing cancel observationally and one can exchange release and
replacement on those answers. The last obligation disappears for
clipping. Existing clients can use `wp_compatible` at a single call.

## Native observations

The [test](../examples/conversion/check_conversion.py) checks signed
boundaries, preserves the identity of an overflow raised by
`__index__` and promotes an integer-subclass warning to an exception.
A receiver changes its class inside `__index__`. The replacement
constructor observes the new class name in its message before the
integer finalizer runs. A second constructor raises a different
exception, which reaches the caller unchanged. The test uses CPython's
observed release timing. The pure policy allows the more general
callback behavior described above.

## Graph execution

[NumberObservation.v](../theories/Runtime/NumberObservation.v) uses
the [integer subclass graph](long-order.md) with three choices. The
caller can request clipping or supply a class whose constructor either
succeeds or raises. The fixture reserves separate error identities and
checks the provisional overflow by identity. Its replacement service
models the chosen outcome. The native test separately exercises the
Python constructor and the class change described above.

The trace includes the provisional report, clearing its indicator and
releasing the temporary with the final error, if any. In this world
`projection_at` proves that the chosen original model agrees exactly
for fitting answers. On larger integers the clipping result can be
identical while the new trace contains extra observable events.

The [Iris proof](../theories/Iris/NumberObservation.v) constructs the
initial object graph and acquires a class root only for a non-null
argument. Clearing the error consumes the provisional indicator root.
Replacement issues another indicator root while preserving the
caller's class loan. `finished` realizes the operation as an update
of the graph and history. [ObservedSize.v](../examples/conversion/ObservedSize.v)
specializes the generated client proofs to these outcomes, including
the warning path where validation drops the integer before the
conversion can inspect it.
