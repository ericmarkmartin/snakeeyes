# Reading a private tuple during replacement

A tuple builder can replace an initialized slot while it still owns the
only reference to the tuple. The tuple may hold the last reference to the
old element. When can a destructor
read the new element?

The target is CPython 3.13.15 with the GIL. In `Objects/tupleobject.c`,
`PyTuple_SetItem` first checks the tuple family, reference count and
index. On success `Py_XSETREF` evaluates the old slot, writes the new
pointer and only then calls `Py_XDECREF` on the previous pointer. The
destructor can run synchronously inside that final call. A private tuple
with one complete row is enough for a direct `PyTuple_GetItem` read.

## What is guaranteed

* `Runtime/OccupiedTuple.v` derives the intermediate world from the
  existing `Construction.fill` transition. `displacement` identifies both
  the visible replacement and the world passed to `on_item_release`.
  Release may still change the world before the setter returns.
* `Iris/OccupiedTuple.v` exchanges the caller's new root for the old edge
  of the tuple. `retain_observed` describes a possible observer which
  retains the replacement, then consumes the old root. It accounts for
  every occurrence even if two references have the same identity.
* `CPython/TupleDisplace.v` proves the occupied success path with the
  generated CPython setter, including `Py_XDECREF` and `Py_DECREF`.
  The C builder initially keeps one root per initialized slot. After the
  write the proof installs the updated row in the graph, moves the new
  contents from roots to edges and gives the old root to the decrement.
  The tuple remains private and fully initialized.
* `CPython/DropContinuation.v` separates the zero-count object and the
  other objects' counts. On this branch `TupleReentry.ready_while_dying`
  excludes the dying object from every installed tuple slot. The proof of
  `wp_reentrant_get` uses the CPython getter with the same tuple row and
  restores it. The borrowed read does not increment the replacement.
* `CPython/TupleReentryClients.v` connects these steps to the generated
  `client_tuple_fill` wrapper. In particular `wp_client_retained` proves
  that the old object cannot be deallocated if another occurrence
  survives. `wp_client_same_value` applies this even to a one-slot tuple.

The generic setter proof distinguishes an actual zero-count callback
from a decrement that returns directly. It accepts the implementation
of the last-reference action as a linear continuation, and does not
require that action on the retained path. This matters for a destructor
which needs a writable cell exactly once. Having a slot as the only
visible reference alone does not rule out an immortal physical count.

## An observer in the C API

`examples/construction/construction.c` contains the translated
`client_tuple_observer` capsule destructor. Its payload borrows the
containing tuple, and its context points to a caller-owned output cell.
The destructor reads slot zero and stores that exact borrowed pointer in
the cell. `Observer.wp_observer` proves the code using the language-neutral
capsule contracts at the C binding. `CPython/TupleObserver.wp_observe`
links the same code to the CPython tuple getter during the zero-count
continuation. It takes the capsule address lookups as subcalls.

The native fixture in `inspect.c` creates a one-slot tuple and installs
an unnamed capsule as its sole item. It sets the context and arms the
destructor only after insertion, then replaces the capsule with a new
reference to the supplied Python value. `check_construction.py` checks the
observed identity and the precise reference-count delta for an object, a
list and a dictionary. The tuple is alive when the result cell is read.
The adapter that builds this scenario is native test code. The callback
and setter wrapper are the generated C clients.

The scope is a valid, in-bounds overwrite in a fully initialized private
tuple. The caller supplies a fresh builder and an owned incoming item.
The observer borrows the payload and context only
for the enclosing call. This argument
does not authorize mutation of a tuple after publication.
