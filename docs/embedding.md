# Embedding and restarting Python

[Embedding](../theories/Runtime/Embedding.v) describes serialized runs of
the main interpreter on its owning thread, outside `Py_RunMain`. The
host supplies the operations for startup and cleanup. A run begins with
the configured paths and the choice of whether to install signal
handlers. `Py_Initialize` selects installation and `Py_InitializeEx`
accepts either 0 or 1 in this profile. A second call during a run
preserves the exact world and its existing signal policy.

The [Iris contract](../theories/Iris/Embedding.v) requires a startup
reservation for calls that bring up a new interpreter. The binding must
exclude fatal initialization errors for that use. A repeated call
requires no such reservation. The proof `run_configured` composes a
[setter](preconfiguration.md) with startup. The installed strings can
be replaced during startup, while the caller keeps its independent
source. Shutdown returns ownership of the paths held at that point.

## Observing a shutdown

The [query client](../examples/embedding/embedding.c) reads
`Py_IsInitialized` and, when that is false, `Py_IsFinalizing`.
The following observations hold at the indicated stable points in the
[pinned implementation](https://github.com/python/cpython/blob/v3.13.15/Python/pylifecycle.c#L2021-L2085).

| Point | Initialized | Finalizing | Client result |
| --- | --- | --- | --- |
| Fresh process | 0 | 0 | 0 |
| Running, including Python exit handlers | 1 | 0 | 2 |
| Stream cleanup and after finalization | 0 | 1 | 1 |
| Restarted | 1 | 0 | 2 |

The finalizing pointer remains set after shutdown until runtime
initialization resets it. This is a CPython detail. The query rule
requires an unchanged view across both calls and does not permit racing
a restart. A callback can use a read-only view without acquiring the
right to finalize the interpreter itself.

The [shared shutdown prefix](../theories/Runtime/InterpreterShutdown.v)
runs the threading shutdown, pending calls and interpreter exit handlers.
The main interpreter then stops workers and switches the public flags.
A failure during either Python stream flush produces a final status of
`-1`. Cleanup between the two passes can trigger arbitrary callbacks.
Interpreter deletion precedes the [low-level callback drain](exit-callbacks.md)
and host cleanup. The host's final flush does not set the Python flush
status.

`Py_FinalizeEx` returns the status. `Py_Finalize` hides it. Both
consume the live state even when a flush fails. On a dormant process
both are no-ops and `Py_FinalizeEx` returns zero. Thus
`Py_Finalize(); return Py_FinalizeEx();` loses any earlier failure.

## Resources and tests

[EmbeddingStorage](../theories/Iris/EmbeddingStorage.v) instantiates the
live process with a main thread, interpreter registry, running guards,
and a runtime with no pending exception. `publish_main` starts a fresh
scheduler and fresh status resources. `enter_runtime` allows ordinary
calls with a changed world when the same main thread and scheduler are
restored. `retire_main` accounts for the retired state after the
implementation supplies its cleanup transitions. The separate
[interpreter run](interpreter-run.md) rules allow visits to child
interpreters and the resulting retired entries.

The [Caesium binding](../theories/CAPI/Embedding.v) and
[generated proofs](../examples/embedding/Proof.v) cover all six
functions, repeated startup and shutdown, and observation after a
cycle even when flushing failed. The [standalone native driver](../examples/embedding/embed.c)
uses a Python exit handler and a failing stream whose flush calls a C
observer. A low-level callback checks the order without calling Python.
The test exercises three starts and verifies the flags, signal policy,
flush failure and the status lost by the void finalizer.
