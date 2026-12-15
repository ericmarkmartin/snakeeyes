# Single-phase modules in interpreter state

`PyState_AddModule`, `PyState_FindModule` and `PyState_RemoveModule`
operate on the current interpreter's modules-by-index list. This table
is separate from `sys.modules`. Its indices come from the shared
[module definition model](module-def.md). The binding requires the
current interpreter and GIL and lends the definition's index and slots
pointer. The `lend_header` rule recovers the initialized header after the
operation, using the index in the resulting world. The more general
`lend_view` allows the slots pointer to live in immutable published
storage. The client chooses exclusive or published access before the
call and recovers the same mode afterward. `concrete_fields` gives the
original exclusive contract.

A non-null slots pointer identifies a multi-phase definition even when
the array has only the terminator. Lookup then returns NULL. Both
mutations fail with a Python exception. For ordinary definitions,
lookup returns a borrowed module or NULL without changing the pending
error. The `client_retain` proof promotes the lookup immediately with
`Py_XNewRef` and recovers a strong reference on a hit.

## Allocation and callbacks

Addition may allocate a list and append `None` placeholders. A failed
append preserves already appended placeholders. A successful insertion
stores a strong reference to the module. Removing replaces the slot by
`None` without shrinking the list. An allocated slot can be cleared
repeatedly.

Both operations publish the new cell before decref'ing a displaced
module. The `vacant_add` theorem identifies the final resident for an
initially empty index. When an old module is released, the model records
the updated table immediately before finalization. Native weak-reference
callbacks demonstrate that the finalizer can observe the replacement
or cleared slot and install another module before the outer call returns.

## Fatal preconditions

The checks follow CPython 3.13.15 `Python/import.c:450–588`.
The public manual's return-code descriptions alone are insufficient for
these cases.

* Adding a null definition or adding the identical module to its
  occupied index calls a fatal handler. Another module at that index is a
  supported replacement. The contract requires a valid module associated
  with the non-slotted definition and a positive index. The native
  implementation asserts the latter in a debug build.
* Removal requires a non-null definition. For a non-slotted definition
  the interpreter must have an allocated list and the index must be
  positive and in bounds. A missing table, invalid index or out-of-range
  index triggers a fatal handler.

The Iris contracts expose these guards as premises. Native tests exercise
duplicate addition, null addition, removal at index zero and out-of-range
removal in separate processes with core dumps disabled. Each must abort
with the corresponding diagnostic.
