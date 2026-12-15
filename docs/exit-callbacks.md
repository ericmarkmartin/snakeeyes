# Low-level exit callbacks

[`Py_AtExit`](https://docs.python.org/3.13/c-api/sys.html#c.Py_AtExit)
registers a process-wide C function with no arguments and no result.
[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/pylifecycle.c#L3478-L3510)
keeps up to 32 registrations. On success it pushes the function and
returns zero. A full stack returns `-1` and keeps its old contents.

The [runtime relation](../theories/Runtime/ExitCallbacks.v) covers a
serialized registration interval, for example a single-threaded
embedding registering functions while the interpreter is live. Each
successful registration requires a callable target that remains valid
through cleanup. The contract excludes competing producers and a
shutdown race. It makes no persistence guarantee for registrations
made between interpreter runs.

The [Iris specification](../theories/Iris/ExitCallbacks.v) transfers
a callback proof and its payload on success. Failure returns both.
The [C binding](../theories/CAPI/ExitCallbacks.v) requires a non-null
function address. For `client_pair`, the verified return value counts
the successful registrations.

| Return | Installed callbacks, newest first | Resources retained by the caller |
| --- | --- | --- |
| 0 | Neither | Both callbacks and payloads |
| 1 | First | Receipt for the first, callback and payload for the second |
| 2 | Second, first | Both receipts |

The process calls [low-level exit functions](https://github.com/python/cpython/blob/v3.13.15/Python/pylifecycle.c#L2242-L2255)
after deleting the interpreter. Python-level exit handlers run much
earlier in [interpreter shutdown](../theories/Runtime/InterpreterShutdown.v).
Low-level callbacks receive a separate host predicate. Implementations
must ensure that these callbacks use no Python APIs and leave the
registration stack alone. The model removes each entry and releases
the lock before calling it, then flushes the standard output and error
streams when the stack is empty.

[ExitStorage](../theories/Iris/ExitStorage.v) records permanent receipts
by registration position. The same function pointer can be registered
twice with separate resources. A reserved log entry closes the stack
and excludes another registration or drain. The `sealed_drain` proof
composes pop, callback and flush specifications. On a normal return it
produces one completion per registration, the archive and an empty
runtime stack. The partial-correctness proof promises no termination
of cleanup or eventual shutdown.

The [generated C proof](../examples/exit_callbacks/Proof.v) verifies
the forwarding call, an inert cleanup function, and both registration
branches. The [native check](../examples/exit_callbacks/check_exit_callbacks.py)
launches fresh processes with zero, one and two free slots. Its C
markers write to standard output after interpreter deletion so the
test can observe partial success, reverse order and duplicate
registration.
