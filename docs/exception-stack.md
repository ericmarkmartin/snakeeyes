# Exception roots and handlers

The **pending** exception says which error a call is propagating. The
**handled** exception is the first nonempty slot found by walking the
current frame and its enclosing frames. Both can be present. Each occupied
slot holds an independent [object root](iris.md), even when the pending
and handled exceptions are the same instance.

[Runtime/ExceptionStack.v](../theories/Runtime/ExceptionStack.v) defines
the stack and connects it to [Runtime/State.v](../theories/Runtime/State.v).
A runtime supplies a projection from worlds to stacks and proves
`reflects_handlers` for the observable handler and the local edit. Then
`change_local` proves that a change releases exactly the previous local
slot. Clearing that slot exposes an enclosing handler before any callback
from releasing the displaced instance. A callback can change the world
again.

## Moving references

[Iris/ExceptionStack.v](../theories/Iris/ExceptionStack.v) combines the
object graph, pending root and handler stack in `thread_state`. The
`handlersΣ` ghost map uses frame depth to distinguish recursive calls.
Pushing suspends the old frame and returns a `frame_ticket`. The
`frame_suspended` rule shows that its saved stack is a proper suffix of
the active one. Popping requires the ticket for the immediate caller.
The runtime keeps hidden handlers alive throughout.

| Operation | Ownership effect |
| --- | --- |
| `take_pending` | Move the pending root to the caller, leaving a clear indicator. The reverse direction restores it. |
| `replace_pending` | Install a supplied reference before handing the old one to cleanup. |
| `enter_handler` | Move the pending root to a new handler slot and clear the indicator. |
| `copy_handled` | Give the caller a new reference to the visible handler, if present. |
| `set_handled_state` | Keep the caller's reference, install a separate one, then release the displaced local slot. |
| `reraise_handled` | Copy the visible handler into an empty pending indicator. |
| `pop_handler` | Restore the caller's handler stack and transfer the current slot's root out. |

`pending_handled_alias` opens the root multiset and proves a lower bound
of two logical roots for a shared instance. These counts impose no
particular storage or garbage collection algorithm.

## Reentrant cleanup

`save_for_cleanup` saves the caller's pending root while the callback
runs with an empty indicator and a new, empty local slot. The caller's
handled exception remains visible through that slot. On return the rule
restores the caller's stack and indicator, keeps the callback's new graph,
and transfers both temporary roots out for reporting or release.

`cleanup_write_and_reraise` demonstrates this rule. A callback stores an
object in an attribute, installs that object as the local handler and
reraises it. After both temporary roots have been released, the new
attribute still keeps its target alive and the original exception is
pending again.

For [context managers](context-managers.md), `finish_handler` restores
the outer handler and resolves suppression, propagation or replacement.
If callback code can replace the current handler, `enter_editable_handler`
saves an extra reference to the original. `finish_edited_handler` uses
that saved instance and returns the changed local slot separately.

These rules describe resource transfers. A binding still supplies
exception construction and chaining, traceback semantics, finalizer
effects, reporting of unraisable errors and the machine-level operations.
