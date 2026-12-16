# Resizing a bytes object

The `bytesrealloc` mode extracts `_PyBytes_Resize` and
`_Py_NewReferenceNoTotal` from CPython 3.13.15's
`Objects/bytesobject.c` and `Objects/object.c`. The resize helper
is internal. It is reached from the public
[`PyBytes_Concat`](cpython-bytes-concat.md) path for an exact bytes
object with one reference. The direct helper accepts a broader set
of inputs. It requires a readable, writable argument slot and a
valid object there, including on the wrong-type branch.

The generator checks the signatures against CPython and the projected
translation unit, as well as the layouts of the projected fields.
It spells out the implicit pointer conversion of `*pv = 0` because
RefinedC would otherwise generate a four-byte integer value at an
eight-byte pointer store. It replaces the offset of `ob_sval` with
the checked unsigned constant 32 and the terminating character
literal with integer zero. Each replacement requires exactly one
matching site and the generator compares compiled native code before
and after these substitutions on the pinned x86-64 target. This check
is specific to that target and compiler. The filename for
`_PyErr_BadInternalCall` is an external literal. The translated
reference-reset wrapper coincides with the existing
`_Py_NewReference` wrapper in this configuration, checked by
`br_same_reference`.

## Dispatch

`wp_br_bad` verifies the short-circuit guard, assignment of NULL
before the decrement, and the diagnostic at line 3176 followed by
returning −1. Its two call premises allow a destructor to reenter
and change the cleared slot. A caller wanting the slot to stay
cleared must show that the calls preserve it.

`wp_br_same_words` verifies the unchanged-size path, down through
`Py_TYPE`, `PyType_HasFeature`, `PyBytes_GET_SIZE` and `Py_SIZE`.
It restores the pointer, type and size words and the flags. The
reference count and byte payload are never needed, even on a
subclass or when both sizes are zero.

`wp_br_change` distinguishes resizing from zero, resizing to zero
and the remaining case. `wp_br_positive` then reads the signed
eight-byte count with the extracted `Py_REFCNT`, using both
`low_count` and `upper_half`. It selects a shared copy or the
unique-reference path, returning all fields to the corresponding
continuation. In particular, the unique-reference branch by itself
gives no guarantee that the allocator can safely resize a subclass.

## Tracing and allocation size

`wps_br_trace` verifies the destroy event on the original address
before any reallocation. `ReferenceTrace` records the four generated
basic blocks by label. `wps_reftracer_track_at` checks those blocks in
the resize body and also serves the original creation and destruction
sites. With a registered tracer, the continuation receives the
resources restored by the event callback. The state of the tracer
may change during this call. With tracing disabled there is no call.

`wp_br_amount` verifies the unsigned allocation size 33 + n without
assuming that this quantity fits in a signed word. Even the largest
nonnegative `Py_ssize_t` leaves room for the header in `size_t`.
The signed limit belongs to `PyObject_Realloc`. If allocation fails,
`wps_br_free` verifies the old-block free, the call to
`PyErr_NoMemory` and the −1 return, given the free and reporting
operations.
