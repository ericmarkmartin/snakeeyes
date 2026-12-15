# Audit hooks

The contract models `sys_audit_tstate` in CPython 3.13.15
`Python/sysmodule.c` lines 240–419. A native hook returning a negative
status must establish an exception. The caller lends a non-null event
name throughout dispatch. The binding uses the checked, fixed call shapes
generated for each variadic arity.

## Entry points

* `PySys_AuditTuple` accepts a tuple, including subclasses, or a null
  pointer. It validates the object before checking for listeners. Passing
  an object requires an attached thread. A non-tuple triggers a type error.
* `PySys_Audit(event, NULL)` and `PySys_AuditTuple(event, NULL)` satisfy
  the same proved contract. They also work before initialization with no
  attached thread.
* The [single-object client](../examples/audit/audit.c) takes format `O` and one
  `PyObject *`. For a tuple the `tuple_format_equiv` lemma gives the same
  operation as the tuple API. A non-tuple is packed as a singleton. A
  null argument causes a system error only when building the arguments.
  The [generalized rule](../theories/Runtime/AuditPlan.v) agrees with
  this client for one object, including a null argument.

[The entry-point proof](../theories/Iris/AuditEntry.v) derives the
null-format rule directly from the event phase and derives the tuple
entry from the null-format and one-object entries. It assumes services
for type inspection, constructing the type error and borrowing the
literal `O` for the nested call. [The original C client](../examples/audit/General.v)
retains its one-object guarantee when supplied with the generalized
contract via [the compatibility lemma](../theories/CAPI/AuditCompat.v).

The no-thread and no-listener paths skip argument construction. A
successful dispatch restores a saved exception. A failing dispatch
propagates the new one and releases the saved exception. A successful
integer return therefore does not imply a clear indicator on entry or
exit.

## Building the event arguments

The [variadic clients](../examples/audit_plan/audit_plan.c) use the same
[nested plans](build-groups.md) as `Py_BuildValue`. Their formats are
non-null C strings. The [binding](../theories/CAPI/AuditPlan.v)
requires that the whole format be free of the byte `N`, even in a
group or in `N&`. CPython checks that condition ahead of its early exits.
An empty string builds the empty tuple. A nonempty string invokes the
builder even when there are no arguments in the C argument list.
For instance, `[()]` produces a singleton tuple containing a list
whose only member is the empty tuple.

[The phase proof](../theories/Iris/AuditPhase.v) saves the tracing
choice before conversion and detaches the pending exception. Only then
does [the worker](../theories/Iris/AuditPlan.v) read the typed format
and argument stream. When there are no listeners or probes, the worker
returns every converter precondition intact. On the active path a
single `O&` can return a tuple subclass. The [packing proof](../theories/Iris/AuditPrepare.v)
uses that very object without calling its length method. A non-tuple
requires a singleton allocation and a release of the temporary on
either exit. Parenthesizing the converter always creates an outer tuple.

[The two-converter proof](../examples/audit_plan/Callbacks.v) gives the
complete builder trace under a successful allocation and cleanup model.
Even if the first converter fails, CPython still calls the second.
A successful temporary from this cleanup is released. A second failure
leaves the first exception pending. No hook runs. Releasing a previously
saved exception is a separate step and can still affect the final state.
The general relation also includes failure of the temporary allocation.

[The C specialization](../theories/CAPI/AuditLink.v) proves the
contract from the argument reader, converter dispatch, construction,
exception and notification services, and a simulation of the C entry
body. It leaves that simulation as an implementation obligation.
[Native tests](../examples/audit_plan/check_audit_plan.py) observe both
the status and the identity of the exception. They exercise reentrant
events, registration during conversion, a denied event, malformed
counted UTF-8, tuple identity and converter cleanup.

## Dispatch

The model visits global C hooks in order. Each successful call can add
a new hook that participates in the same event. The optional tracing
probe runs next. Only the interpreter hook path needs to decode the
event as UTF-8. It obtains an iterator and consults each hook's
`__cantrace__` attribute before invoking it with the event name and
tuple. `vector_hook` supplies the ordinary vectorcall implementation of
this callback. The tracing state is restored before releasing a failing
hook. An error skips all subsequent hooks.

The [Iris implementation](../theories/Iris/AuditInstall.v) derives
the notification premise in the phase proof from smaller services.
It reads each [native chain entry](../theories/Iris/AuditNative.v) in
the current world. Its [interpreter loop](../theories/Iris/AuditPython.v)
keeps the event name, argument tuple and iterator live across each
callback. The [hook proof](../theories/Iris/AuditHook.v) releases the
temporary attribute value even if testing its truth fails.
[Event dispatch](../theories/Iris/AuditDispatch.v) releases the iterator
before the decoded name, and the event phase releases the arguments last.

Both loops use the [guarded loop rule](../theories/Iris/GuardedLoop.v).
A back edge must make progress in a concrete implementation. The rule
proves partial correctness even when a hook keeps adding more hooks.
The service assumptions include access to the hook list across name
decoding, an iterator permission, callback contracts, tracing operations
and reference releases. They do not establish termination or verify
CPython's thread state layout.

The native tests exercise no-listener behavior, argument identity,
singleton packing, appending hooks during dispatch, truth and attribute
failures, tracing and pending errors. `embed.c` checks both empty forms
before and after startup. The separately built full-header `probe.c`
uses `PySys_AddAuditHook` to observe native ordering, refusal and raw
event bytes. This observer stays outside the Limited API clients.
