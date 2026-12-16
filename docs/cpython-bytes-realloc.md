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

## Moving or growing a private bytes object

`wp_br_unique_trace` follows the positive, unequal-size, count-one
branch through both tracing sites, the allocator and the stores.
`br_owned` includes the original object-domain ticket, a full
header, the payload, the writable hash and a trailing writable
byte. A destroy callback must still supply a reallocation ticket
with the same type pointer and payload when it returns. The
allocator can change the object's address. On success the create
callback sees a count of one. CPython then reads the caller's slot
again. `br_resume` requires writable fields at the address found on
that second read, so a reentrant change of the slot cannot silently
reuse permissions from an earlier read.

`wp__PyBytes_Resize_unique` specializes both tracing sites to
disabled tracing. The proof combines the two count halves, packs
the old words and payload into a single block, and applies the
ordinary reallocation prefix guarantee. `br_prefix` transfers the
type pointer, with its provenance, and exactly the first
`min(oldsize, newsize)` payload bytes needed by the postcondition.
The object can stay put or move. The reset count, signed size,
trailing NUL and invalidated hash (−1) all come from verified
stores. A growing result also supplies the remaining writable
suffix. Its contents are unspecified and must be initialized before
exposing them. As for the [constructor](cpython-bytes-new.md),
payloads shorter than seven bytes need `bytes_bounds` for the full
40-byte layout on success.

On failure the proof returns the actual NULL representation
stored in the caller's slot. `br_memory_general` uses the ordinary
allocator contract, under which `val_to_loc` may decode a null
pointer from more than one byte representation. The generated cast
leaves these bytes unchanged. A client needing a canonical slot can
use `br_memory_canonical`, with a callback promising canonical NULL
on failure. `wp_realloc_canonical` checks the public allocator's
guard directly, so an oversized allocation needs no such guarantee
from the callback.

`wp_br_reserved` links the canonical version to the extracted
`PyObject_Realloc` and `PyObject_Free` dispatchers and the
preallocated `PyErr_NoMemory` path. It starts with a private
`bytes_record`, a clear exception and a reserve heap. Success
restores the reserve and gives the new private record with the
preserved payload prefix. Failure frees the original allocation,
leaves a canonical NULL in the slot and reports the selected
pending exception. The registered allocator callbacks, their
ownership protocol and the concrete type and reserve fields remain
inputs. No external pointer to the original payload is retained.

## Empty and shared cases

When the old length is zero, `wp_br_from_empty` calls
`_PyBytes_FromSize` with zero initialization disabled and installs
its result before dropping the old reference. The reverse case
`wp_br_to_empty` installs the empty singleton from the interpreter's
static storage. Both cases run before the reference-count test.

For positive unequal sizes with a shared count, `wp_br_grow` uses
the private constructor, tests its result and copies exactly the old
payload via the verified memcpy model. The new suffix remains
writable. Shrinking calls `PyBytes_FromStringAndSize` on the old
payload. `wp_br_shrink_char` verifies the one-byte singleton lookup,
while `wp_br_shrink_many` checks a fresh allocation and copy using
only read access to the prefix being kept. The public constructor
returns canonical NULL on error. The private constructor permits
any null encoding returned by the reporter.

These rules transfer the slot and old fields to the decrement
continuation. For a zero target the C code returns success directly.
Otherwise it reloads the slot **after** the decrement, so reentry
during release can affect the returned status. `wp_br_return`
relates the status to the value observed on this last read.

For a count greater than one, `wp_br_clear_counted`,
`wp_br_char_counted`, `wp_br_trim_counted` and
`wp_br_grow_counted` discharge the decrement through CPython's
`Py_DECREF` with the checked unsigned
[immortality test](reference-counts.md). The original header is
restored with a count reduced by one for mortal objects and unchanged
for immortal objects. These corollaries need no finalizer contract.
They retain the constructor's class-count, size-bound and error
reporting premises where allocation can occur.
