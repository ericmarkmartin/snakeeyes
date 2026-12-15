# From interpreter startup to process cleanup

The [scheduler bootstrap](../theories/Iris/ThreadBootstrap.v) and
[shutdown](../theories/Iris/ThreadShutdown.v) rules work with abstract
state and interpreter identities. The implementation supplies the
initialized fields, the transition to disposable fields and the
postcondition of disposing of them. The resource proofs track
registration, ownership, lock transfer and retirement. Native
initialization, object cleanup and finalizer code are separate
implementation obligations.

## One run

1. `start_main` in [InterpreterRun](../theories/Iris/InterpreterRun.v)
   creates the main interpreter registry and scheduler from the
   supplied initialized state. The worker owns the only attached
   thread state and its lock.
2. `visit_main` consumes fresh child identities and a shared lock
   domain. It updates both registries and runs the child's field
   cleanup obligations. The restored scheduler differs only by the
   retired child thread entry. The interpreter registry likewise
   records the retired child. The result is another `main_running`
   resource that supports another visit.
3. [Quiescence](../theories/Runtime/ThreadShutdown.v) requires that
   all remaining live registrations belong to the current state and
   main interpreter. It permits arbitrarily many retired entries.
   `shutdown_main` retires the current registration and interpreter.
   Its postcondition rules out any attached state or held lock in
   the resulting schedule. The native worker remains detached.
4. `guarded_shutdown_main` also requires the process and interpreter
   running shares to have been recovered. A client holding a live
   guard excludes this shutdown. `interpreter_cycle` proves the full
   sequence with a single visit and both cleanup postconditions.

This profile assumes no intervening scheduler changes during the
visit. [SubinterpreterStorage](../theories/Iris/SubinterpreterStorage.v)
also provides a shutdown continuation where callbacks can change the
scheduler before returning the last child state.

## Process callbacks

`shutdown_with_callbacks` in
[InterpreterExit](../theories/Iris/InterpreterExit.v) begins after
threading shutdown, pending calls and interpreter-level exit handlers.
It retires the last state and interpreter while keeping the process
in its finalizing phase. At this point the host supplies the
[low-level callback stack](exit-callbacks.md).

The proof closes registration, consumes one callback resource per
entry, flushes the streams and invokes the supplied runtime close
operation. The postcondition includes the registration archive, the
completions, the stopped host state and both finalized stages. The
callback, pop, flush and close operations are abstract bindings.
The result applies to normal returns and requires their respective
contracts.
