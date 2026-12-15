# Synchronous context managers

[Runtime/ContextManager.v](../theories/Runtime/ContextManager.v) describes
one manager after the expression that produced it has run. The control flow
follows the [Python 3.13 language reference](https://docs.python.org/3.13/reference/compound_stmts.html#the-with-statement).
The body includes assigning the value produced by `__enter__` to any
`as` target, so a failed assignment also needs an exit call.

The `capture` relation looks up and binds `__enter__`, then looks up and
binds `__exit__` in the world left by the first lookup. Both lookups start
on the class and use its effective method resolution order. A descriptor
getter can return a different object and change the world. The bound exit
method is saved **before** invoking the bound enter method.

A lookup or enter failure releases temporary references without invoking
the exit method. Once enter succeeds, each completing body path calls the
saved method. Even if enter or the body has replaced the class attribute,
the exit call still uses the original bound result.

| Body outcome | Exit behavior | Result |
| --- | --- | --- |
| Normal, including a control transfer | Returns any object | Drop that object without testing it and continue with the original transfer |
| Exception | Returns a truthy object | Suppress the error and resume after the block |
| Exception | Returns a falsy object | Propagate the original error |
| Exception | Truth conversion raises | Propagate the conversion error |
| Any | Exit raises | Propagate the exit error |

On a normal path, the arguments represent three Python `None` values. On
an exceptional path the exit method receives the type, value and optional
traceback of the handled exception. The model separates this exception
from a newly pending error. Releasing objects and restoring the previous
handler can change the world.

## What the Iris proofs establish

[Iris/ContextManager.v](../theories/Iris/ContextManager.v) proves
`implement_manager` by composing seven contracts for special lookup,
releasing a temporary, invoking enter, running the body, invoking exit,
testing the exit result and restoring the handler. The binding consumes
one reference to the manager. It carries the saved exit reference across
the enter call, the body and any truth conversion. A normal transfer can
also carry a logical resource, such as an owned return value.

The `saved_exit_across_override` proof uses the object graph to show that
a captured class target stays live while fresh lookup sees a replacement.
For a descriptor, the lookup contract supplies a reference to its bound
result. The `finish_indicator` proof restores or releases the original
exception root, including when a replacement is another reference to the
same object.

These are partial correctness rules. A binding supplies the primitive
operations and justifies their effects, including any exception chaining
and cleanup. Async managers and source-language translation remain open.
