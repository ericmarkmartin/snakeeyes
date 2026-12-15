# Simulated interrupts and signal delivery

The contracts in `Signals.v` follow the observable behavior of CPython
3.13.15 `Modules/signalmodule.c`. The world records each requested bit
separately from the aggregate flag. The model parameters supply the
platform range, SIGINT number, handler table, thread eligibility and
wakeup effects.

* `PyErr_SetInterruptEx` returns −1 for an invalid number and preserves
  any existing exception. A valid number returns zero. Default and
  ignored dispositions skip queueing. A queued request sets one bit,
  so multiple requests for the same signal can coalesce.
* `PyErr_SetInterrupt` requests SIGINT and discards the status.
* `PyOS_InterruptOccurred` tests and consumes only the SIGINT bit on an
  eligible thread. Consuming it leaves the aggregate flag untouched.
* `PyErr_CheckSignals` first allows a scheduled collection. An eligible
  thread with the aggregate flag set clears it and scans the individual
  bits in ascending order. Each bit is cleared before consulting the
  current handler. A missing handler leads to an unraisable diagnostic.
  A failing callback stops the scan, restores the aggregate flag and
  leaves its exception pending. The callback effect includes argument
  materialization and dropping the result.

The proofs in `examples/signals` cover two composed clients. One requests
and consumes SIGINT under an enabled disposition, preserving the previous
exception. The other requests delivery and checks signals, exposing the
exception and the rescheduled flag on failure. A separate lemma shows
that checking an otherwise empty set clears a stale aggregate flag if
collection is idle and the thread is eligible.

These are serialized client rules for an initialized interpreter. They
permit reentrant changes to the signal state through modeled callbacks,
including garbage collection and unraisable diagnostics. Independent
concurrent arrivals, OS signal-handler execution, locking and the
async-signal safety of C implementations require separate reasoning.
The native tests simulate signals through the C API inside a test process
and restore the previous handlers. The adapter in `inspect.c` queues
multiple requests between interpreter evaluations.
