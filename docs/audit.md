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
* The other generated `PySys_Audit` client takes format `O` and one
  `PyObject *`. For a tuple the `tuple_format_equiv` lemma gives the same
  operation as the tuple API. A non-tuple is packed as a singleton. A
  null argument causes a system error only when building the arguments.
  The model excludes consuming format `N`. Additional checked call shapes
  can supply their argument construction through `Audit.audit`.

The no-thread and no-listener paths skip argument construction. A
successful dispatch restores a saved exception. A failing dispatch
propagates the new one and releases the saved exception. A successful
integer return therefore does not imply a clear indicator on entry or
exit.

## Dispatch

The model visits global C hooks in order. Each successful call can add
a new hook that participates in the same event. The optional tracing
probe runs next. Only the interpreter hook path needs to decode the
event as UTF-8. It obtains an iterator and consults each hook's
`__cantrace__` attribute before invoking it with the event name and
tuple. `vector_hook` supplies the ordinary vectorcall implementation of
this callback. The tracing state is restored before releasing a failing
hook. An error skips all subsequent hooks.

The native tests exercise no-listener behavior, argument identity,
singleton packing, appending hooks during dispatch, truth and attribute
failures, tracing and pending errors. `embed.c` checks both empty forms
before and after startup. The separately built full-header `probe.c`
uses `PySys_AddAuditHook` to observe native ordering, refusal and raw
event bytes. This observer stays outside the Limited API clients.
