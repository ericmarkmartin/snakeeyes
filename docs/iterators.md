# Iterators and return values

The [cursor rules](../theories/Runtime/IteratorObjects.v) describe the
two built-in iterator constructors and their next slots. Creation
allocates an iterator with a strong reference to each source. Its
initial state records an index of zero or a callable and a sentinel.
A sequence must pass the structural sequence test. The callable
constructor defers invoking the first argument until iteration.

A sequence iterator checks the index limit before fetching the item.
The callback may have changed the cursor when it returns. The rule
`index_yield` derives an increment from the original index when that
callback preserves the cursor. An `IndexError` or `StopIteration` clears
the sequence and ends iteration.

A callable iterator compares its sentinel on the left to each new
result. Equality consumes the temporary and ends iteration. An exception
from the comparison propagates through cleanup. If a recursive call has
already exhausted the iterator, the outer call drops the temporary
without comparing it. The model separates object release from clearing
the cursor because either can run finalizers.

## Sending

[Send.v](../theories/Runtime/Send.v) gives priority to `am_send`. When
it is missing, sending `None` to an iterator invokes its next slot.
Other inputs call the object's `send` method. A successful fallback
result is a yield. The fallback converts raw exhaustion to a final
`None` and a raised `StopIteration` to its carried value, retaining the
value before releasing the exception. The two cases are distinguishable
when the carried value differs from `None`.

| Native result | Output reference | Pending exception |
| --- | --- | --- |
| `PYGEN_NEXT` (1) | Owned yielded item | None |
| `PYGEN_RETURN` (0) | Owned final value | None |
| `PYGEN_ERROR` (−1) | NULL | Propagated exception |

The [generic Iris rule](../theories/Iris/Send.v) sees only logical
results and handles. The [output binding](../theories/CAPI/Output.v)
owns the writable pointer slot for the duration of the call. The
[binding equivalence](../theories/CAPI/Send.v) recovers a concrete
status, initialized slot and reference ownership on every path.

`next_and_send` relates the public operations for a deterministic
next slot. They can have different cleanup effects when only one
keeps the stop value. `send_stopped_callable` proves a distinct case.
If the callable raises `StopIteration(value)`, the callable iterator
itself clears that exception and signals raw exhaustion to its caller.
Sending then returns `None`. The theorem takes the connection between
the runtime's next slot and the cursor rules as a premise.

The [generated client](../examples/send/send.c) keeps only a final return
value. Its [proof](../examples/send/Proof.v) checks the branch, local
storage and ownership transfer, including re-entry during a decref.
`wp_take_stop_value` gives the exact carried object for a known next
handler. The [native tests](../examples/send/check_send.py) cover a
generator, Python-defined iterator and method, source exhaustion,
exception identity and a callable that re-enters its own iterator.
