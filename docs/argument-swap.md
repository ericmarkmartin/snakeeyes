# Reading exception arguments around a release

Both [Limited API clients](../examples/argument_swap/argument_swap.c) call
`PyException_GetArgs` to save the old tuple, then `PyException_SetArgs`
to install a replacement. They return a second strong reference, sampled
at different points relative to `Py_DecRef` of the saved tuple.

Suppose the old tuple holds an object whose finalizer sets
`owner.args = owner.spare`. The caller passes a distinct replacement tuple.
The native cases observe the following results.

| Old tuple retained elsewhere | Operation order after the setter | Returned tuple | Field at client return |
| --- | --- | --- | --- |
| No | Get, drop | Replacement | Spare |
| No | Drop, get | Spare | Spare |
| Yes | Either | Replacement | Replacement |

The third case delays the finalizer. Dropping that extra reference changes
the field to the spare while the caller still owns the replacement.
A repeated element in the old tuple runs the finalizer only once.
The [native test](../examples/argument_swap/check_argument_swap.py) checks
all these cases, including reference counts before and after the caller
releases the result. A self-assignment case removes the field and the
caller's input, then checks that the answer alone keeps its element alive.

## Contracts

The [pure relation](../theories/Runtime/ArgumentSwap.v) names the state
immediately after the setter and the state after the explicit release.
The getter samples the chosen state. A caller can derive that the late
result agrees with the final field unconditionally. For the early result
to agree with the value passed to the setter, the caller needs evidence
about the setter's return state. The shared field relation permits reentry
while the setter releases its old edge. Holding a strong reference to
that old tuple can justify a sharper account of that release.

The [Iris rule](../theories/Iris/ArgumentSwap.v) tracks both inputs on loan,
saves the getter's strong reference across the setter, and consumes it
exactly once. It returns a separate owned answer and preserves the pending
indicator. The premise `readable` requires the exception to be recognized
at the actual second getter. An early read needs no premise about the
termination of a subsequent callback.

The [Caesium proof](../examples/argument_swap/Proof.v) handles both
generated bodies with the same rules for [local pointer
storage](../theories/CAPI/PointerLocal.v). The local bytes alone carry
no right to use a Python object. `wp_body` separates the C statement
proof from the four API calls. `wp_swap` supplies those calls using
the public [field](exception-fields.md) and release contracts. The
underlying getter, setter and release procedures are assumptions of
this theorem.
