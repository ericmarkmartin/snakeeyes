# Buffer lifetime and bytearray updates

An [object-backed buffer](https://docs.python.org/3.13/c-api/buffer.html#c.Py_buffer.obj)
keeps its exporter alive until the consumer releases the view. The consumer
can acquire two views of the same object and release them in either order.

* `Runtime/BufferExports.v` identifies each view by its exporter, storage,
  byte length and writability. A request for write access demands a
  writable result. A request that only needs reads can receive either.
* `Iris/BufferExports.v` gives each active export one unique registration
  and one logical root of its exporter. `issue_export` acquires that root
  from the object store. `register_export` accepts an existing root.
  `two_export_roots` counts aliases even when they have the same layout.
* `retire_export` consumes the registration and hands the root to cleanup.
  For implementations that unregister before invoking arbitrary release
  code, `retire_with_release` passes the intermediate table and the root
  to a continuation. Cleanup can reenter and create another export. The
  table after cleanup comes from the continuation. The intermediate
  deletion alone says nothing about that final table.

The ticket carries no permission to read or write bytes. The binding
accounts for addresses, shape, strides, memory access and callbacks.
A temporary view with no exporter needs its own storage lifetime.

## Full, contiguous bytearray views

`Runtime/ByteArrayExports.v` and `Iris/ByteArrayExports.v` give a storage
model for this specific exporter. An outstanding ticket pins the current
storage identity and extent. A separate fractional `byte_fact` describes
the current data. Any fraction suffices to observe an initialized cell.
A write through a view requires a writable ticket and the full fraction.
A read-only view can observe updates through another alias once the
writer shares the new fact. Actual memory operations must still be
justified by the binding, as in [the string buffer clients](string-buffers.md).

`run_exported_resize` specializes the existing resize contract. With a
ticket outstanding, requesting the same size succeeds immediately. Any
other nonnegative size incurs an `ActiveExport` error and preserves the
array contents. This follows the [order of the checks in CPython
3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/bytearrayobject.c#L189-L209).
The proof only requires every tracked export to be visible to the
runtime's export check. Additional, untracked exports are allowed.

`commit_resize` accounts for the logical effect of a successful change
when no tracked tickets remain. It makes no promise that an allocation
succeeds. `exported_bytearray_lifecycle` opens two views of a one-byte
array, writes 42 through the writable view, observes it through the other
view, and retires both. After releasing just the writer the reader still
pins the layout. A subsequent successful growth to two bytes can move
the storage and leaves the new cell uninitialized (`None`).
