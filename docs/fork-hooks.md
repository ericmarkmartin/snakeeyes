# Fork hooks and child recovery

The pinned Linux [CPython 3.13.15 fork hooks](https://github.com/python/cpython/blob/v3.13.15/Modules/posixmodule.c#L586-L730)
run on the main thread of the main interpreter. The embedding must
establish this requirement and its other fork safety conditions in
`main_ready`. The specs cover normal returns. A fatal failure while
repairing the child has no returning transition.

`Runtime/ForkHooks.v` models each callback pass from its own list
snapshot. Before hooks run in reverse registration order. The two
after passes run in registration order. A new hook registered during
the pass can affect subsequent snapshots. Calling a hook, releasing
its result, reporting an unraisable exception and releasing the
snapshot can all change the world. A failed copy skips that pass and
reports its exception. A failed callback reports its exception and
allows later callbacks to run.

| Call | Transition |
| --- | --- |
| `PyOS_BeforeFork` | Run before hooks, take the import lock, stop workers and lock the registry. |
| `PyOS_AfterFork_Parent` | Release the registry, resume workers, release the import lock and run parent hooks. This also applies to a failed fork. |
| `PyOS_AfterFork_Child` | Repair runtime state, resume workers before destructors, restore import locking, reset pending signals, finish interpreter and instrumentation cleanup, then run child hooks. |
| `PyOS_AfterFork` | Use the child transition on this backend. |

`Iris/ForkHooks.v` provides a linear process ticket and the contracts
for the three steps. `CAPI/ForkHooks.v` binds them to Caesium.
The generated `client_fork` proof follows a single continuation of
an external host operation. Zero selects the child. A positive process
ID and a negative failure both select the parent. A host interpretation
must supply the appropriate resources for each branch. This model
neither duplicates Iris ownership across address spaces nor proves a
native implementation of `fork`.

`Runtime/ForkRecovery.v` connects the child stage to the
[signal reset](https://github.com/python/cpython/blob/v3.13.15/Modules/signalmodule.c#L2029-L2050).
With no concurrent signal delivery during this step, an immediate
pending signal check returns successfully. If the aggregate flag was
already clear, the reset leaves the individual bits alone. Later
cleanup and callbacks may signal again.

In a child left with just the surviving thread, `restart_child` in
`Iris/ForkRecovery.v` combines a child ticket and a supplied initialized
interpreter with the scheduler and registry in `Iris/ThreadBootstrap.v`.
The fresh ghost names keep the old scheduler tickets separate. This
optional profile requires the caller to establish that hooks and
cleanup left the process quiescent.

The native `examples/fork_hooks` check runs in a dedicated
single-threaded process. It exercises actual child and parent paths,
the legacy alias, a simulated host failure, callback registration
during a pass, and an unraisable exception. The parent waits for and
checks the exit status of each child.
