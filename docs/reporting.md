# Exception reporting and hooks

The reporting model follows CPython 3.13.15 `Python/errors.c` and
`Python/pythonrun.c`. The operations have void C results. The contracts
describe changes to the exception indicator, the world and any
borrowed argument handles.

## Displaying an exception

`PyErr_DisplayException` and `PyErr_Display` start and finish with a clear
indicator. The first argument to the legacy function is ignored. If
`sys.stderr` is Python `None`, display stops before touching the exception.
A missing stream triggers the diagnostic dump path. With a live stream,
a supplied valid traceback is installed only if the exception lacks one.
The runtime tries the standard library traceback helper first. An
unavailable or failing helper leads to the recursive display and flush
fallback. The model describes these as callbacks and handles their
errors separately.

## Reporting an unraisable exception

`PyErr_WriteUnraisable` takes a pending exception and an optional subject.
The preparation effect covers normalization and possible synthesis of
a traceback from the current frame. The model records the five hook
arguments, passes the hook and argument object to auditing, then routes
the report to the hook or default handler. Lookup, audit, argument
construction and hook failures carry different secondary reports. For
a failing user hook, the hook itself becomes the subject.

In `examples/reporting`, `client_confirm` immediately takes the indicator
after reporting. Its proof establishes a NULL result and clear indicator,
including when the user hook raised.

## Printing and process exit

`PyErr_PrintEx` snapshots the pending exception, its type and traceback.
A nonzero flag requests four independent best-effort updates to
`sys.last_exc`, `last_type`, `last_value` and `last_traceback`.
`PyErr_Print` always requests those updates. An audit failure matching
`RuntimeError` suppresses the hook. Other audit failures use the
formatted unraisable route before continuing. A missing hook falls
back to display. A failing hook normally displays both the secondary
and original exceptions in that order.

A `SystemExit` can terminate the process at entry or after a hook fails.
The pure relation distinguishes `Finished` and `Exited`. The exit
operation includes code extraction and process termination as a
parameter. The Iris and Caesium rules cover returning calls and require
evidence excluding both exit paths. The `safe_hook` and `inspected`
lemmas give sufficient conditions. An arbitrary callback's own
nonlocal process termination is outside these contracts.

Native checks run the two process-exit cases in fresh interpreters,
observe distinct exit codes and test audit routing in another isolated
process. The remaining tests cover traceback attachment, fallback
printing, hook failures, publication of last-exception fields and
missing hooks.
