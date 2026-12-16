# Unicode resizing in CPython

The `unicoderesize` generator extracts `PyUnicode_Resize`,
`unicode_resize`, `resize_copy` and the `Py_TYPE` accessor from
CPython 3.13.15. The generated module retains the preprocessed bodies
for inspection. The extraction checks the function signatures in
the original and projected units, both diagnostic sites and both
`Py_SETREF` expansions. The two expansions declare temporaries
with identical names in different C scopes. RefinedC gives them
one local namespace, so the projection renames the first pair.
It spells the four GNU `typeof` uses as explicit pointer types.
The generator compares the original and projected native object
code at `-O2` on the pinned target.

## Entry and diagnostics

`UnicodeResizeEntry.wp_PyUnicode_Resize` proves the exported
control flow. It checks the address of the caller's slot before
reading its contents, then checks for NULL, the Unicode feature
and a nonnegative requested length in that order. Rejection
calls `_PyErr_BadInternalCall` with the filename and line from
the pinned source. The proof preserves the length’s signed
encoding when forwarding the accepted request.

`UnicodeResizeDiagnostic` connects the generated `client_resize`
to the rejection paths. `wp_client_resize_no_slot` uses line
1907. `wp_client_resize_null` and `wp_client_resize_bad` use
line 1913 and return the original slot. These theorems start
from a clear error indicator, use the extracted thread and
diagnostic bodies and require a formatter contract for installing
the error. The tests of invalid arguments describe the pinned
implementation.

## Worker and ownership

`UnicodeResizeWorker.wp_unicode_resize` proves the internal
worker. Equality with the old length wins even when both lengths
are zero. For a changed length it installs the empty singleton
when the request is zero. A positive change to a nonmodifiable
object requests a copy. A modifiable object selects compact or
indirect storage. Only the compact result needs a direct slot
assignment, since its address may have changed. An indirect
resize can mutate the object and return its own status.
The worker theorem exposes separate contracts for these helper
calls. It makes no general promise that failure leaves all
storage unchanged.

The worker uses `Py_SETREF` for the empty singleton and for a
successful copy. It reloads the old pointer from the slot, stores
the replacement and only then releases the old reference.
`SetSlot` proves this sequence and is also used by bytes
concatenation. A release callback can use the new slot.
The old left reference of an ordinary copying
[Unicode append](cpython-unicode-append.md) is released earlier,
before the final store.

`UnicodeResizeFixed.wp_client_resize_same` follows the generated
C client through both checks and the real length read with no
count or allocation requirements. On a zero request with a positive
old length, `wp_client_resize_zero` obtains the empty string from
the runtime and passes the already-written slot into the release
contract. `wp_client_resize_zero_shared` discharges that release
with the actual decrement and sign-bit test for a count above
one, requiring both halves of the count word.

## Resizing a shared object

`UnicodeResizeCopy.wp_resize_copy` proves the extracted copy
helper. It first requests a new object with the old storage
class. Only a successful allocation triggers the reads of the
old length and the copy of the shorter of the two lengths.
`UnicodeResizeMinimum` accounts for each evaluation of the
length accessor in the expanded minimum expression.

`UnicodeResizePrefix.ur_prefix` separates the initialized
prefix from the writable bytes after it. Growth preserves the
old text without assigning code points to the new suffix. The
receipt covers the entire object, including the separately
initialized terminator. On shrinkage, `ur_complete` recovers a
complete encoded string in the original storage class. Discarding
the only large code point need not narrow the storage class.
`UnicodeCopyAt.wp_uj_copy_span` admits a fractional loan of just
the copied source units. The proof uses the existing fast-copy
and byte-copy implementations with the original stride.

`UnicodeResizeClient.wp_client_resize_reserved` connects
`client_resize` to the copy helper for a changed, positive length
and a count above one. The receiver may be a Unicode subtype.
The test for uniqueness fails before the exact-type check.
On success the slot contains the new allocation, its type count
has advanced and the previous reference has been decremented
with the same sign-bit rule as in the zero case. On allocation
or size failure the caller still owns the original slot and count,
and the error indicator contains a memory error. Both outcomes
preserve the original header and text. The concrete proof shares
the allocation and memory-error reserve assumptions of
[Unicode concatenation](cpython-unicode-append.md). It requires
neither allocation success nor a destructor for the shared receiver.

The native tests in `examples/string_mutation` check shortening
and oversized requests with held references, identity on equal
lengths and a subtype destructor observing the replacement slot.
