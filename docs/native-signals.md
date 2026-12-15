# Native signal dispositions

`PyOS_getsig` and `PyOS_setsig` query and replace the operating
system's action for a signal. They operate independently of the
[Python handler table and pending bits](signals.md). The model
covers the [3.13 pthread target with sigaction](https://github.com/python/cpython/blob/v3.13.15/Python/pylifecycle.c#L3568-L3631).

The [pure rules](../theories/Runtime/NativeSignals.v) distinguish an
unreadable signal number, a valid but unchangeable disposition, and a
successful replacement. The profile assumes stable queryability
while a signal slot is owned. Installation can still fail on a
readable signal. Failure returns `SIG_ERR` and leaves the slot intact.
Success returns the previous handler. The new action uses an empty
additional mask and `SA_ONSTACK`.

**Restoring a handler can change delivery semantics.** The old extra
mask, restart flag and extended argument convention are absent from
the returned handler value. The proof `flags_lost` shows that a
second successful replacement using the previous address leaves a
different action whenever the original flags differed.

The [Iris rules](../theories/Iris/NativeSignals.v) allow fractional
read access. Replacement requires full ownership and a persistent
safety proof for a user handler. The binding must justify the
one-argument convention and asynchronous safety of that function,
including its code lifetime. Observing an address supplies no such
proof. The rules assume all competing disposition changes respect
the same slot protocol.

The [C binding](../theories/CAPI/NativeSignals.v) distinguishes
`SIG_ERR`, `SIG_IGN`, `SIG_DFL` and opaque handler addresses.
On this target a null result means the default disposition. The
[client proofs](../examples/native_signals/Proof.v) include a set
followed by a query. The [native test](../examples/native_signals/inspect.c)
observes the flag changes and restores the full saved action using
`sigaction`. It sends no signals.
