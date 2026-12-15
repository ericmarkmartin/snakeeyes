# Process termination

[Termination](../theories/Runtime/Termination.v) distinguishes a request
to the host from a normal return to C. `RequestExit n` carries the full
C integer passed to the host's exit operation. A parent process may
observe only part of it. `RequestAbort message` records a fatal request
and its diagnostic text. It makes no promise that the text reaches a
working output device.

The `Py_Exit` profile assumes a serialized embedding outside a running
command-line driver. The [Iris proof](../theories/Iris/Termination.v)
constructs this contract by composing [finalization](embedding.md)
and the host exit operation. On a dormant interpreter the requested
status is preserved. On a live interpreter either Python stream flush
can override it with 120. The host receives the recovered process
resources. The C caller never receives them back.

`Py_FatalError` consumes a readable message and the host's emergency
reporting precondition. That precondition must cover diagnostic work,
including possible callbacks. It offers no orderly cleanup guarantee.

## What the C proof establishes

[The Caesium binding](../theories/CAPI/Termination.v) supplies an extra
continuation for the host. It asks a client to justify every allowed
terminal outcome. For example, a caller with no information about
flushing must be prepared for the requested status or 120. A caller
with evidence for a dormant host needs only the requested status.

[The generated proofs](../examples/terminate/Proof.v) show that the
forwarders implement these contracts and that their normal WP
postcondition can be false. This is partial correctness. A divergent
call could also satisfy the normal WP. Delivery of the host request,
termination of the process and the OS result require implementation
and host assumptions.

[Native tests](../examples/terminate/check_terminate.py) run each
case in a separate helper process. They check the exit status and a
low-level cleanup marker on the ordinary paths. The fatal test disables
core files, captures the diagnostic and expects `SIGABRT` without the
marker.
