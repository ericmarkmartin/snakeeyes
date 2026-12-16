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

## Moving compact and indirect storage

The `unicodemove` generator extracts `resize_compact`,
`resize_inplace`, `_PyUnicode_HAS_UTF8_MEMORY` and
`_PyUnicode_SHARE_UTF8`. It checks the accessed members against
the native declarations, including the Unicode data union,
the runtime tracer and the original function signatures.
The projection names the Unicode records and selects the sole
accessed union member `data.any` at offset 56. It removes the
disabled assertion in the comma operands of the two length stores
and both indirect-data accesses. The four kind reads use the
checked `snakeeyes_unicode_kind` accessor. The generator compares
the original and projected workers at `-O2`, retaining references
to both static functions so the compiler emits both bodies.

The compact worker computes the byte request with the same
signed arithmetic as `PyUnicode_New`. `UnicodeAllocationMath`
shares the bounds check, terminator multiplication and header
addition across the two proofs. `UnicodeMoveMeasure` selects
the 40-byte header only for compact ASCII. Compact Latin-1 and
wider representations use a 56-byte header. A request above
`allocation_limit` calls `PyErr_NoMemory` before any cache or
reference-tracing operations.

`UnicodeMoveCache` proves the conditional free of a separate
UTF-8 allocation and the stores clearing the cache length and
pointer. These happen before reallocation, so a failed resize
may already have invalidated an old UTF-8 view.
`UnicodeMoveTrace` verifies the destroy event on the original
address. Its callback may change the active tracer.
`UnicodeMoveRequest` handles the cast and NULL test on the
result of `PyObject_Realloc`. The proofs use explicit contracts
for the calls made in each of these steps.

`UnicodeMove.wp_resize_compact` composes the complete control
flow through these steps. Its second modifiability check may
select a copy. That fallback releases the original reference after
a successful copy, before the outer worker writes the caller's slot.
After a reallocation attempt the compact helper always calls
`_Py_NewReferenceNoTotal`. It passes the original address on
failure and the returned address on success. The failure path then
reports a memory error. On success it writes the length, reads the
kind and data address again, and invokes `PyUnicode_WRITE` to
terminate the payload.

`UnicodeWriteUnit.wp_PyUnicode_WRITE_value` tracks the exact bytes
stored by a width-specific write. This matters for a later raw copy.
A numerical equality with zero by itself would allow bytes carrying
pointer provenance. `UnicodeWriteZero.wp_PyUnicode_WRITE_zero`
proves that this literal terminator is the canonical zero unit at
all three widths.

The generic compact theorem takes separate obligations for the
second modifiability probe, cache management, trace callback,
reallocation, reference creation and error reporting. Its success
postcondition requires access to the new length cell and terminator
after any creation callback. It allows an allocator to return the
same or a different address.

## Private compact resize through the generated client

`UnicodeMoveClient.wp_client_resize_private` follows the generated
`client_resize` and the extracted `PyUnicode_Resize` to a change
between unequal lengths with a positive target. The caller supplies
a private compact Unicode object, its slot and type flags, the
function entries, an allocator table and its callback contract, and
the memory-error reserve. The object is exact, unhashed and not
interned, has a count of one and has no separate UTF-8 allocation.
The creation and destruction tracer is disabled. The theorem
allows all four compact storage classes and both allocator outcomes.

The size and type tests and both calls of `unicode_modifiable` borrow
their fields from the same writable object. `UnicodeMoveLoan` and
`UnicodeMoveProbe` return those permissions for the eventual move.
`UnicodeCacheCompare` and `UnicodeCacheCheck` give separate proofs of
the extracted cache predicates, including the effect of short-circuit
evaluation on the required pointer reads. For this client the
compact ASCII branch skips the cache fields. In the other classes
the NULL cache pointer suffices to avoid a data-pointer comparison.

`UnicodeMoveImage`, `UnicodeMoveHeader`, `UnicodeMovePack` and
`UnicodeMoveUnpack` transfer the actual contiguous bytes to and from
the allocator. In particular the header includes the object type
pointer, seven bytes of padding and, where present, the empty cache
fields. The proof uses the preserved prefix of the old block on
success. The extracted `PyObject_Realloc` dispatches via the fixed
table to a callback operating on blocks with aligned tickets.
`UnicodeMoveMemory` then uses the extracted
`_Py_NewReferenceNoTotal` and `new_reference` bodies to restore the
full count to one. This also happens on a failed realloc.

On success the slot contains the resulting address. There is no
decrement at the old address. The postcondition owns the typed
object and its new terminator, and identifies exactly the surviving
prefix. Shortening preserves all characters up to the new length.
Growth leaves the suffix open for initialization before publication.
On overflow or allocation failure the slot and original object
remain owned and unchanged, and `UnicodeMoveReserve` establishes
the pending memory error via `PyErr_NoMemory`.

The native cases also exercise sole-owner growth, shortening and
oversized requests for all four classes. They pass the sole
reference by address, write the entire new suffix through
`client_write` before publishing it and verify that the original slot
still supports a write after the failed request.

## Indirect data buffers

`UnicodeInplace.wp_resize_inplace` verifies the second resizer
extracted by `unicodemove`. The Unicode header stays at its original
address. Its data pointer at offset 56 names a separate buffer, so
the requested byte count is `(n + 1) * kind` without a header.
The extra unit holds the terminator. `UnicodeInplaceMath` proves
the first size guard equivalent to the signed byte bound for all
three kinds.

The proof distinguishes a shared UTF-8 cache from a separate one
before calling the allocator. A shared cache follows the successful
reallocation. A separate cache can already have been released and
cleared when reallocation fails. On success the code publishes the
data pointer, updates the shared cache if present, stores the length
and writes the zero terminator through `PyUnicode_WRITE`. Only then
does it check the four-byte `wchar_t` bound. A negative return from
this final check still carries the updated fields and buffer.
`uin_late_check` proves that only one- and two-byte kinds can pass
the first check while failing the second. The arithmetic result
does not establish that allocations of this size can succeed.

This control-flow theorem is conditional on services in `uin_resize`
for inspecting the header, cache management, allocation and reporting
errors. It does not establish that standard public constructors can
produce a modifiable noncompact string.

`UnicodeInplacePhysical.wp_resize_buffer` supplies the header and
data-buffer services. The proof recovers full write permissions after
the data and cache probes. `uin_header` owns a state-byte loan, the
length, the data and cache fields, the data allocation and any separate
cache allocation. The view is empty, aliases the data, or has a distinct
address with its own ticket. Data reallocation uses the object domain
with a pointer-alignment guarantee. Freeing a separate cache uses the
memory domain. No independent ticket is needed for the shared view.

The success and late-error paths both establish `uin_image`. This
relation identifies the exact byte length, the common prefix preserved
by realloc and the zero unit written at the new end. It leaves newly
added characters unconstrained. The theorem works at the storage level
and does not assert that arbitrary inputs or uninitialized suffixes are
valid Python strings. `uin_outcome` separates first-guard failure, where
all fields survive, from realloc failure, where the old data is still
owned but a separate cache is gone. Error reporting and the two
allocator interfaces are still parameters here.

`UnicodeInplaceClient.wp_client_resize_indirect` links this storage
proof to the generated `client_resize` through `PyUnicode_Resize`,
`unicode_resize` and `unicode_modifiable`. It assumes a positive changed
length, an exact object with one owner, no stored hash or interning
and the indicated noncompact layout. These are conditional premises.
The ordinary private-string native cases exercise the compact path.
In the pinned `Objects/unicodeobject.c`, `unicode_subtype_new` allocates
a noncompact subtype's data with `PyMem_Malloc`, and `unicode_dealloc`
frees it with `PyMem_Free`. The exact-type test fails for these objects
before `unicode_resize` could reach `resize_inplace`. Its object-domain
reallocation premise cannot be instantiated by substituting that
memory-domain ticket.

The indirect client result preserves the caller's slot, reference
count, hash and type fields in all three error cases and on success.
`UnicodeInplaceReserve.uin_result` identifies which fields and allocator
tickets remain and distinguishes a recovered memory error from an
empty error indicator. The proof uses the extracted `PyErr_NoMemory`,
`PyObject_Realloc` and, for a separate cache, `PyMem_Free`. The pinned
allocator tables share the reserve's runtime address. Their callback
contracts and the initial reserve resources remain inputs.

## Compact strings with a populated UTF-8 cache

`UnicodeWarmClient.wp_client_resize_warm` starts with a uniquely owned
compact non-ASCII string and a separate UTF-8 cache. A previous UTF-8
view need not add a reference to the string. The resize proof takes
back exclusive ownership of the cached bytes, including their trailing
zero. Other callers must finish their borrowed accesses first.

`uw_text` includes the same `cached_block` as the UTF-8 writer. It
tracks the cache metadata and bytes independently of the character
array. Resize needs no correctness assumption about the encoding of
the old cache. `UnicodeCacheAddress` uses exclusive first bytes to prove
that the two addresses differ. `UnicodeInplaceWarm` uses the same fact
for the separate-cache case of an indirect string.

The size guard precedes the cache check. On overflow, `uw_result`
returns the original cache and the pending memory error. Otherwise
the extracted `_PyUnicode_HAS_UTF8_MEMORY` reads the actual cache and
inline data pointers. CPython calls `PyMem_Free` and clears both cache
cells before `PyObject_Realloc`. The proof then recovers the same
empty-cache record used by the private move proof. Even a failed
reallocation no longer returns the old cache. On success the client
owns the resized prefix and new terminator.

The native tests populate caches using `PyUnicode_AsUTF8AndSize`
before oversized requests, growth and shrinking, including text with
an embedded zero. They check the unchanged view after a size-guard
failure and obtain a fresh view after each successful change. They
also exercise compact ASCII, where the view is inline.

### Replacing the final owner with the empty singleton

`UnicodeWarmZero.wp_client_resize_warm_zero` covers zero-length
replacement of a nonempty compact string with a separate cache.
The generated caller reaches the empty singleton shortcut and
publishes it through `Py_SETREF`. The decrement then takes the old
object from one reference to zero. The proof follows `_Py_Dealloc`
into `unicode_dealloc` with tracing disabled.

Destruction differs from resizing here. The cache allocation is freed
through `PyMem_Free`, but its metadata is never reset. The compactness
check skips the indirect data field. `UnicodeWarmBlank.uw_reclaim`
takes back the stale pointer's storage, the padding, the count and
type words, character bytes and zero terminator as one raw allocation.
The type's `tp_free` slot passes this block to `PyObject_Free`. Both
callbacks still have to honor their own allocator contracts. No
reference to the old string or access to its bytes survives in the
postcondition. The native test also checks the zero-length result
after warming the cache.

## A subtype with a single owner

`UnicodeSubtypeLinked.wp_client_resize_subtype` covers noncompact
subtypes with an indirect data pointer. The initial type's Unicode
flag must be set and its address must differ from the base type's.
The constructor layout in `unicode_subtype_new` motivates these
premises. The constructor and its `tp_alloc` callback remain outside
this proof.

For a changed positive length, `unicode_modifiable` fails even with
a count of one. An existing hash can stop the test early. Otherwise
the state has no interning bits and the exact-type comparison fails.
The extracted `resize_copy` obtains the source class and length and
uses `PyUnicode_New` and `_PyUnicode_FastCopyCharacters` to copy
the shorter of the old and requested lengths into an exact base
string. A growth result owns uninitialized space after this prefix
and a zero terminator at the requested index. The copy proof returns
the entire old data pointer, state byte and character storage.
`UnicodeCopyAt` and `UnicodeResizeReserve` share the byte-copy and
allocation proofs with the borrowed, multiple-owner case.

On failure the slot and all old fields survive alongside the reserve's
pending memory error. On success the slot is updated before the old
count reaches zero. `LastDispatch.wp_last_dispatch` follows
`Py_DECREF` and `_Py_Dealloc` through selection of the destructor.
It supports a tracer callback, disabled in this reserve instance.
The subtype's `tp_dealloc` contract receives the published slot,
new prefix, old fields, zero count, and any additional resources
supplied by the caller. The result after this callback is its own
postcondition. For Python-defined classes, `subtype_dealloc`,
including finalization and possible resurrection, remains an
implementation obligation.

The native tests use a Python `str` subclass with a finalizer recording
the address stored in the slot. They check an oversized request
followed by a shrink or growth, with and without a warmed UTF-8 view. Failure preserves
the cached address and skips the finalizer. The finalizer sees the
new address on success. A growth test initializes the additional
character before reading the result.

### Reclaiming noncompact storage

`UnicodeIndirectDrop.wp_unicode_dealloc_indirect` follows the
extracted base destructor on a live, noncompact, uninterned Unicode
object. Its cache may be absent, shared with the data or distinct.
`UnicodeInplaceTests.uin_probe_from` lets the destructor and the
indirect resize proof share the real pointer tests while retaining
their respective storage permissions and allocator domains.

`UnicodeSubtypeBody.us_raw` includes the final zero code unit even
for an empty string. A separate cache owns its own allocation and
terminator. `us_warm_cache` derives distinct addresses from the
exclusive spans. The destructor calls `PyMem_Free` on a separate
cache first, then on the character buffer. A shared view causes only
the latter call. The 64-byte prefix returned by
`UnicodeSubtypeDrop.wp_unicode_dealloc_subtype` includes the stale
pointer storage, padding, count and type words. The `tp_free`
continuation can supply any additional storage needed for a larger
object or a GC allocation.

Two client results instantiate the direct C subtype case.

- `UnicodeSubtypeDirect.wp_client_resize_direct` handles a positive
  length change with copy and reserved error recovery.
- `UnicodeSubtypeZero.wp_client_resize_direct_zero` handles publication
  of the empty singleton in place of a nonempty receiver.

These specializations require a 64-byte object-domain allocation
with no GC prefix, the base `unicode_dealloc` installed as
`tp_dealloc`, and `PyObject_Free` as `tp_free`. The allocation
callbacks must satisfy their own contracts. This profile discharges
the destructor call for the standard C slots. A Python class with
a finalizer still uses the separate callback premise above.
