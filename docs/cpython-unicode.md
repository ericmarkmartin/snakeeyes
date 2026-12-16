# CPython Unicode constructors

The [unicodefrom extraction](../scripts/generate-cpython-runtime) takes
five functions from CPython 3.13.15 in `Objects/unicodeobject.c`.
It checks the declarations against the compiled C types, including
`size_t`, the error-handler enum, the two exception globals and the
members used to reach the empty string in `_PyRuntime`. The generated
code refers to external addresses for the three diagnostic literals.

## One decoder for four entry points

[UnicodeDecode](../implementations/cpython/UnicodeDecode.v) proves that
`PyUnicode_DecodeUTF8Stateful` inserts `_Py_ERROR_UNKNOWN` as a four-byte
unsigned zero and forwards both optional pointers to `unicode_decode_utf8`.
`PyUnicode_DecodeUTF8` supplies NULL for the consumed count.
[UnicodeWorker](../implementations/cpython/UnicodeWorker.v) expresses the
remaining worker obligation using the stateful decoder model. The worker
must implement the parse, handler effects, count updates, result ownership
and exception state specified there.

[UTF8Parse](../theories/Runtime/UTF8Parse.v) proves that a successful
complete parse of nonnegative inputs consumes everything and yields valid
text whose shortest UTF-8 encoding is exactly the original input. The
proof checks the second octet at the shortest-form, surrogate and
upper-limit boundaries. Together with
[UTF8Roundtrip](../theories/Runtime/UTF8Roundtrip.v) this gives an
equivalence for complete parses.

The theorem `final_utf8_call` uses that equivalence when the caller omits
the consumed pointer. It derives the ordinary UTF-8 codec law from
the stateful law under compatible text views, error-handler evidence
and effects. The `shared_decoder` construction supplies a compatible
profile. Malformed input can still produce a value if the actual error
handler permits recovery. A counted request has different behavior.
For example, [UnicodeClients](../implementations/cpython/UnicodeClients.v)
links the generated prefix client for bytes `41 f0 9f` to the extracted
stateful entry. On success it reports the leading A and a count of one,
leaving the incomplete scalar for the next call.

## Worker paths through the ASCII scan

The `unicodeworker` mode translates the full definition of
`unicode_decode_utf8`, including its writer loop and both error exits.
Generation preserves the Unicode kind and error-handler enums and the
writer declaration from the preprocessed source, checks the accessed
writer fields and checks the signatures of all nineteen helper calls.
It replaces five string literals by external addresses, erases the
checked release-build assertion and spells out two implicit pointer
truth tests inside `&&` and `||`. For those two tests generation checks
that the optimized native object is unchanged, with the static function
retained via its address.

[UTF8Frame](../implementations/cpython/UTF8Frame.v) frames out the
untouched writer storage. [UTF8Start](../implementations/cpython/UTF8Start.v)
proves that the zero-size branch never reads the input. The
[one-octet branch](../implementations/cpython/UTF8Single.v) tests the
unsigned byte against 128 and reads it again after the optional
count write. These paths call `unicode_get_empty` or `get_latin1_char`.
The helper calls have explicit continuations. An omitted consumed
pointer needs no backing storage. A supplied slot can initially contain
arbitrary bytes of the right layout, as shown in
[UTF8Count](../implementations/cpython/UTF8Count.v).

[UTF8Full](../implementations/cpython/UTF8Full.v) proves the caller side
of the three remaining fast-path calls for longer inputs.
`wp_utf8_no_memory` returns NULL and preserves the count if
`PyUnicode_New(size, 127)` fails. This failure path covers a non-ASCII
single octet as well. On success the proof passes the new object to
`PyUnicode_DATA` and its result to `ascii_decode`.
[UTF8Scan](../implementations/cpython/UTF8Scan.v) accepts any prefix
length from zero to the full input size and verifies pointer arithmetic
and the comparison with the one-past-end pointer. The original input
allocation witnesses liveness. A full copy returns the allocated object
and writes the exact consumed size if requested.

## The native ASCII prefix loops

The `asciiscan` mode translates `ascii_decode` and keeps the original
preprocessed definition in a comment for review. RefinedC requires
distinct local names even in disjoint scopes. The extractor renames
the second pair of word-loop locals and lowers the nested assignment
`*q++ = *p++` using a temporary for the original destination. It verifies
the exact sites, the widths and signatures, and identical optimized
object code on the pinned target. This check covers the extraction
change on that target. It is separate from the proof about Caesium.

[ASCIIScan](../implementations/cpython/ASCIIScan.v) proves the helper
returns the exact length of the leading ASCII prefix, leaves the input
unchanged and overwrites just that prefix of the destination. A NUL
inside a sized input is an ASCII byte.
[ASCIIMask](../implementations/cpython/ASCIIMask.v)
proves that masking a little-endian word with `0x8080808080808080`
yields zero precisely when all eight bytes are below 128. An aligned
source uses word stores followed by scalar copies and requires an
aligned destination. A word with any high bit set is reconsidered
byte by byte. For an initially unaligned source the second loop
advances without stores, skipping whole words when it reaches
alignment. It then calls the
[Caesium memcpy model](../implementations/cpython/MemCopyModel.v)
once, including for a zero-byte prefix. The aligned path requires
no library entry.

The original word guard computes `_p + 8` before comparing with
`end`. [ASCIIMemory](../implementations/cpython/ASCIIMemory.v)
requires this computed pointer to be within the allocation or one
past it at aligned positions through the prefix. The last such
position can be the input end after a successful word load.
An eight-byte extension always suffices.
[ASCIIBuffer](../implementations/cpython/ASCIIBuffer.v)
also gives a tighter bound. If the input ends one byte before the
next aligned address, then a NUL at the end suffices because the
last guard can compute one past that NUL. Arbitrary C strings and
sized buffers do not imply this bound. The proof only reads full
in-range words. No padding contents are read. The guard obligation
concerns pointer formation itself.

[ASCIIStorage](../implementations/cpython/ASCIIStorage.v) gives the
scanner writable storage after `PyUnicode_DATA`. The publication
rule gets the exact initialized bytes back. A partial prefix reaches
the worker's translated writer branch. Its decoding and error handling
remain outside these proofs. [ASCIIClients](../implementations/cpython/ASCIIClients.v)
links the generated ordinary and stateful UTF-8 wrappers and the
NUL-terminated constructor to the extracted scanner. The data service can
also be linked to the accessor proof below. Allocation remains explicit.
The zero- and single-byte ASCII shortcuts require no scanner bounds.

## ASCII results in the decoder model

[UTF8ASCII](../implementations/cpython/UTF8ASCII.v) proves that a
sequence of ASCII octets parses to itself with an empty suffix whether
or not a count is requested. The proof includes zero octets. On these
inputs the stateful and ordinary codec profiles can reuse text
construction effects. The profiles preserve the choice of handler,
the text model and the effects on other inputs.

[UTF8Cache](../implementations/cpython/UTF8Cache.v) links the worker's
zero- and one-octet paths to the addresses of the empty singleton and
the ASCII array. [UTF8Build](../implementations/cpython/UTF8Build.v)
connects these hits to the cache grant, and longer inputs to allocation
and copy. The one-call premise for a longer input can carry any extra
scanner bounds specific to that input. Allocation failure retains the
old slot contents. A successful call writes the input length when
a slot is supplied.

[UTF8Decode](../implementations/cpython/UTF8Decode.v) derives the
language-independent stateful postcondition for this call, preserving
the input, optional error name and output storage. A general worker
contract still needs support for every API-valid ASCII input and
the non-ASCII worker paths. Neither is required to apply the one-call
theorem. [UTF8Clients](../implementations/cpython/UTF8Clients.v)
links the generated stateful client to this result. On a cache hit,
`wp_client_utf8_root` derives the actual returned pointer and a new
root from the selected object's saturated count. The proof does not
access the error name or require any allocation or scan service.

## Constructors and lengths

[UnicodeSized](../implementations/cpython/UnicodeSized.v) checks the
signed length before checking the pointer in `PyUnicode_FromStringAndSize`.
The ordinary initialized-buffer contract allows embedded NULs.
A non-NULL pointer goes through the stateful decoder even for zero length.
For `(NULL, 0)`, [UnicodeEmpty](../implementations/cpython/UnicodeEmpty.v)
follows all seven member selections to the singleton at byte offset
35328. [UnicodeSingleton](../implementations/cpython/UnicodeSingleton.v)
issues an owned root from an existing live object and a share of its
saturated count without incrementing a physical word.

[UnicodeString](../implementations/cpython/UnicodeString.v) proves the
unsigned comparison and signed cast in `PyUnicode_FromString`.
[UnicodeInput](../implementations/cpython/UnicodeInput.v) proves that a
terminated input fits `size_t`. The implementation still checks
`PY_SSIZE_T_MAX`. The external `strlen` contract preserves that input
and returns its exact byte count. The proof loans the prefix to the
decoder and restores the caller's original terminator on both outcomes.
[UnicodeApi](../implementations/cpython/UnicodeApi.v) connects these
proofs to the existing codec specifications. A bounded call needs no
overflow premise, including every diagnostic literal below.

For a known ASCII input, [UTF8Final](../implementations/cpython/UTF8Final.v)
also links the generated ordinary decoder and both string constructors
to the same worker. The supplied text effects apply to this UTF-8
codec. The proof establishes the exact re-encoding relation and
preserves the handler name or source terminator where present. The
one-call lemmas in UnicodeApi allow callers to supply a decoder for the
current input alone.

## Errors and reentry

[UnicodeSizeError](../implementations/cpython/UnicodeSizeError.v) links
the generated sized constructor to the two SystemError diagnostics for
negative size and positive size with NULL input. The negative-size route
also covers a NULL pointer and wins before the pointer check.
[UnicodeDiagnostic](../implementations/cpython/UnicodeDiagnostic.v)
uses the actual `PyErr_SetString`, thread lookup, `_PyErr_SetString` and
`PyUnicode_FromString` bodies for these fixed literals. It takes a
reversible loan of the global class cell, class handle and literal,
and restores them in the world that results from the call. The setter
requires the exception class to remain valid if decoding succeeds. The
message test, object installation and temporary release remain services.

[UTF8Diagnostic](../implementations/cpython/UTF8Diagnostic.v) proves the
two SystemError messages and the ValueError message below are ASCII and
specializes the setter to the actual worker on the selected literal.
This uses the allocation, data and full-scan services for that message.
The proof does not establish padding of CPython's original literal
objects or the native word loop's safety on those objects.

[UnicodeOverflow](../implementations/cpython/UnicodeOverflow.v) handles
the unbounded constructor's overflow route through the same functions.
The nested constructor sees the fixed string `input too long`, so it
cannot take the overflow route again. The model must admit the setter's
resulting exception and world as a failed decode of the oversize input.
The setter can fail while constructing its own message. The native
[codec checks](../examples/codecs/check_codecs.py) cover representative
UTF-8 boundaries, partial input, both empty paths and both sized errors.
They do not attempt an allocation beyond the signed size limit.

## Ordinals and the Latin-1 cache

The `unicodechar` extraction checks the exported `PyUnicode_FromOrdinal`
and both character helpers in the same source. [UnicodeOrdinal](../implementations/cpython/UnicodeOrdinal.v)
proves the signed tests against zero and U+10FFFF before conversion to
`Py_UCS4`. The range includes isolated surrogates.
[OrdinalFailure](../implementations/cpython/OrdinalFailure.v) follows the
invalid route through the same bounded setter as the sized errors.
The class cell and diagnostic string are linked at the call site.
The text model must admit the setter's outcome, including a failure
while building the diagnostic, as a `BadOrdinal` outcome.

[CharCache](../implementations/cpython/CharCache.v) follows
`get_latin1_char` through two arrays of 128 entries. Code points below
128 select 48-byte records starting at byte 39392 in
`_Py_global_strings`. The other entries use 64-byte records at byte
45536 and index the array with the code point minus 128. Generation
checks both offsets, strides, subobjects and element types against the
pinned headers. [CachedText](../implementations/cpython/CachedText.v)
ties these addresses and the empty string to the runtime's text model.
The counted instance requires a live identity for each singleton,
the corresponding successful construction judgement in the unchanged
world and a share of each saturated count. It grants a new logical root
and restores the physical shares. For one known byte,
`wp_client_ordinal_root` in [OrdinalClients](../implementations/cpython/OrdinalClients.v)
only uses the selected object and count.

Larger ordinals reach the adapted `unicode_char` body.
[OrdinalApi](../implementations/cpython/OrdinalApi.v) derives the API
contract with a service for `PyUnicode_New(1, n)` and `PyUnicode_DATA`.
Allocation can raise. On success the service lends the kind byte and
a writable data cell. [CharWrite](../implementations/cpython/CharWrite.v)
proves the store at width two below U+10000 and width four above or at
that boundary. Only the initialized object needs to be published.
[UnicodeAllocation](../implementations/cpython/UnicodeAllocation.v)
shares the result test and local pointer store with the UTF-8 worker.

Cerberus cannot translate the C bit-fields in `PyASCIIObject.state`.
The generator checks for exactly one read of `state.kind` and substitutes
a separately translated helper, `snakeeyes_unicode_kind`. The projected
declaration uses an unsigned int in place of the four-byte bit-field
group. The helper reads the representation byte at offset 32, shifts
right by two and masks off the low three bits. [CharKind](../implementations/cpython/CharKind.v)
proves this operation under a byte loan. The implementation theorem
requires a function-table entry for that helper on the wide route.
Generation checks the 40-byte ASCII and 56-byte compact layouts, compares
optimized native object code before and after the substitution, and
tests the byte expression against the original field on all 256 byte
values. These checks establish evidence for this target ABI. A portable
equivalence proof for translating bit-fields remains open.

The [text checks](../examples/text/check_text.py) compare identity for
all 256 cached ordinals, values across the storage-width boundaries
and exact ValueError messages. The [stateful checks](../examples/stateful/check_stateful.py)
test all 128 single-octet ASCII results with and without a consumed
pointer. They include embedded NULs in longer inputs and provide eight
extra bytes of storage around the word-loop length boundaries.

## Unicode data addresses

The `unicodedata` translation keeps `PyUnicode_DATA` and its two
helpers. [UnicodeData](../implementations/cpython/UnicodeData.v)
proves the dispatcher using only the entries selected by the object's
representation. [UnicodeInline](../implementations/cpython/UnicodeInline.v)
computes byte offset 40 for compact ASCII and 56 for other compact
objects. A one-byte Latin-1 payload uses the latter offset.
[UnicodeIndirect](../implementations/cpython/UnicodeIndirect.v) reads
the `data.any` pointer of a noncompact object at offset 56. It requires
a separate pointer cell and does not dereference the payload.

The extractor projects the union to its sole accessed member and
emits two named byte accessors for `state.compact` and `state.ascii`.
It checks the original and projected layout and signatures, compares
native code with all five inline functions retained and tests both
accessors on all 256 low bytes. The generated file includes the original
preprocessed C for review. The linkage premises name the two projections.
[UnicodeState](../implementations/cpython/UnicodeState.v) shares the
load and shift proof with the kind accessor.
[UnicodeFlags](../implementations/cpython/UnicodeFlags.v)
proves which bits are selected for every combination of the interning,
kind, compact, ASCII and static fields. A fractional state-byte loan
keeps their values consistent across the three calls.

[CompactClients](../implementations/cpython/CompactClients.v) links the
generated ordinal and stateful UTF-8 wrappers through the extracted
accessor, scanner and stores. The allocator supplies the state byte,
correctly sized storage and a rule for publishing the initialized
payload. The proof allows allocation failure before any storage access.

## Compact string allocation

[UnicodeNew](../implementations/cpython/UnicodeNew.v) verifies the
`PyUnicode_New` control flow for every signed size and unsigned maximum.
[UnicodeNewRequest](../implementations/cpython/UnicodeNewRequest.v)
checks the order of the guards. Size zero goes to `unicode_get_empty`,
even with an invalid maximum. Otherwise a maximum above U+10FFFF or a
negative size calls `PyErr_SetString` with the corresponding
`SystemError` diagnostic, in that order. The error paths return NULL.
The appropriate literal and exception cell are part of each helper
obligation.

[UnicodeClass](../implementations/cpython/UnicodeClass.v) and
[UnicodeNewArithmetic](../implementations/cpython/UnicodeNewArithmetic.v)
prove that the division guard admits exactly the positive sizes for
which the total byte count fits in a signed 64-bit integer. It protects
all intermediate operations before the unsigned conversion. For a
positive admitted length `n`, including space for one zero terminator,
the exact `PyObject_Malloc` request is

| Maximum code point | Header bytes | Unit bytes | Request bytes |
| --- | ---: | ---: | ---: |
| 0–127 | 40 | 1 | 40 + n + 1 |
| 128–255 | 56 | 1 | 56 + n + 1 |
| 256–65535 | 56 | 2 | 56 + 2(n + 1) |
| 65536–1114111 | 56 | 4 | 56 + 4(n + 1) |

Overflow and a NULL allocation return the result of `PyErr_NoMemory`.
On success the proof calls `_PyObject_Init` with `PyUnicode_Type`,
computes the inline address and sets the length, the hash sentinel
−1, the state byte and the full-width terminator. Only non-ASCII
records have the separate UTF-8 cache length and pointer. Both are
cleared. [UnicodeRecord](../implementations/cpython/UnicodeRecord.v)
describes the corresponding field permissions before and after these
stores. Its `canonical_zero` predicate retains the exact bytes of the
terminator, including their lack of pointer provenance. The
[wide character copy](cpython-widechar.md) uses this fact when the
caller supplies room for the extra unit. The first `n` units remain
uninitialized. The main theorem
`wp_PyUnicode_New` takes WPs for the reachable helper calls, including
allocation and generic object initialization.

The generator checks the pinned field offsets, type declarations and
the exact five adjacent bit-field writes to the first state byte.
Cerberus lacks these bit-fields. The `unicodenew` extraction factors
those writes into a call to `snakeeyes_unicode_store` and projects the
five stores to one unsigned-byte assignment at offset 32. The
[projected function proof](../implementations/cpython/UnicodeStateStore.v)
executes the generated mask, shift, cast and store. It establishes the
actual low byte with zero interning and static flags, the requested
kind, the compact bit and the ASCII bit. This step needs a separate
function-table entry. The native checks compare optimized code before
and after factoring the original writes, then compare the original and
projected writers at each of the four reachable kind/ASCII pairs.
A native probe also compares whole records after both writers for all
eight kinds, both ASCII flags and every prior byte value, including
padding. These checks concern the pinned target ABI. They do not give
a general C bit-field semantics or a source-level equivalence theorem.

## From allocation bytes to a live record

[UnicodeMemory](../implementations/cpython/UnicodeMemory.v) proves a
two-way ownership equivalence between one aligned object-domain block
of the requested size and its constituent fields, payload, terminator,
padding and ticket. Compact Unicode objects have no GC prefix. The
alignment of each selected unit, including the terminator, follows
from the base alignment and the exact header size.
[UnicodeAllocator](../implementations/cpython/UnicodeAllocator.v)
uses the extracted `PyObject_Malloc` implementation under a fixed
allocator table and its configured aligned allocation callback. The
extracted `_PyObject_Init` sets the object type, establishes a count of
one with an upper word of zero and increments the type count, including
the saturated case. This path assumes the reference tracer is disabled.
A failed allocation leaves the type count unchanged.

[UnicodeReserve](../implementations/cpython/UnicodeReserve.v) proves
the empty return at the runtime singleton and both routes to the
preallocated memory-error reserve. On overflow no allocator entry is
required. On a NULL allocator result, `wp_new_from_reserve` uses
`PyErr_NoMemory` and returns the updated reserve and pending exception.
On success it returns the unchanged reserve. The two branches share a
single tracer field. [UnicodeNewDiagnostic](../implementations/cpython/UnicodeNewDiagnostic.v)
connects both argument errors to the bounded `PyErr_SetString` proof.
The literal contents, class cell and selected message operations remain
explicit.

## Reading an initialized code point

The `unicoderead` mode extracts `PyUnicode_ReadChar` and
`PyUnicode_READ`. The call to `snakeeyes_unicode_kind` uses the same
checked projection as the ordinal path. For the caller-side native
comparison the helper is inlined with the original bit-field read.
Both error exits spell out `4294967295U` for `(Py_UCS4)-1` since this
Caesium cast rule requires the source integer to fit. The extractor
checks both sites, the unsigned constant equality and identical
optimized object code. The original preprocessed C is kept for review.

[UnicodeReadBounds](../implementations/cpython/UnicodeReadBounds.v)
links the type-feature and length calls for a Unicode object, including
a subclass. It reuses the signed, short-circuit bounds test from tuple
access. A negative index is always a miss.
[UnicodeReadHit](../implementations/cpython/UnicodeReadHit.v) gets
the payload address and kind from one state byte, then
[UnicodeFetch](../implementations/cpython/UnicodeFetch.v) reads the
selected code unit at width one, two or four and returns a `Py_UCS4`.
The proof of a miss needs no data-pointer service or payload bytes.
It returns the receiver loan before calling the setter.

[UnicodeReadApi](../implementations/cpython/UnicodeReadApi.v) derives
the existing `read_spec` from read loans for string views and a contract
for reporting an invalid index.
[UnicodeReadDiagnostic](../implementations/cpython/UnicodeReadDiagnostic.v)
links this contract to the actual bounded `PyErr_SetString` path for
`string index out of range`. The model must admit the resulting
exception and world, including a failure during message construction.
The API requires a Unicode receiver, so this result does not cover
`PyErr_BadArgument` for a different type.

[UnicodeRoundtrip](../implementations/cpython/UnicodeRoundtrip.v)
sequences two generated client calls. On successful allocation the
caller can read back any position of a multi-byte ASCII input, or the
sole code point of a freshly initialized wide ordinal. This includes
embedded NUL bytes and isolated surrogates respectively. The allocator
supplies the expected object type, length, state and writable storage.
[UnicodeRows](../implementations/cpython/UnicodeRows.v) builds the
immutable read representation from the actual stores. The sequence
leaves that representation with the caller. It does not prove final
release of the new object.

[UnicodeAllocatedClients](../implementations/cpython/UnicodeAllocatedClients.v)
supplies these loans from the verified allocator and initializer.
For a one-element wide record the request is exactly 60 bytes for
two-byte units or 64 for four-byte units. The ASCII result has
`41 + n` bytes. On success the caller retains the allocation ticket,
the count words, the new type count and a read-only view, including
the initialized terminator. The constructor and reader can run with
the same permissions for the caller's byte buffer and output cell as
before. The alternative error and tracer resources can be provided by
`new_reserve_paths`. The read view hides permission amounts so this
client result alone cannot be used to reconstruct the writable block
for a final free.

## Checked writes and private storage

The `unicodewrite` mode extracts `PyUnicode_WriteChar`, its modifiability
checks, the maximum-code-point test and `PyUnicode_WRITE`. The two
`PyUnicode_KIND` calls require the same explicit accessor entry used
by the reader. The hash access drops a disabled assertion and retains
the signed field at offset 24. For `PyUnicode_CHECK_INTERNED` the
generated helper `snakeeyes_unicode_interned` projects the low two
bits of byte 32. Extraction checks the original helper on all 256
byte values in the target ABI and compares optimized code for the
caller with the original kind expression inlined. These native checks
support the translation. The proof concerns the generated projection.
Caesium orders the calls to obtain the kind and data address. Each
reader restores the shared header byte before the next call.

[UnicodeWrite](../implementations/cpython/UnicodeWrite.v) proves the
dispatcher, including precedence of the four rejection paths. A wrong
type or noncompact representation goes to `PyErr_BadArgument`. A
negative or out-of-range index goes to the index error setter. Only
then does [UnicodeModifiable](../implementations/cpython/UnicodeModifiable.v)
check a unique reference, a hash of -1, no intern status and exact
type. Failure invokes the system error setter. The value error check
comes last, with limits 127, 255, 65535 and 1114111. Successful stores
write one unit at the selected address. Errors need no payload loan.

[UnicodeWriteApi](../implementations/cpython/UnicodeWriteApi.v)
derives `write_api` given a physical row for each storage view,
agreement with the model's width and mutability, and the four
reporting services. The row has to accept the changed cells and
produce the corresponding world transition on a valid write. Before
an error service runs, the unchanged row has been returned. The
service is responsible for the exception and for preserving the
logical contents required by the API.
[UnicodeWriteClients](../implementations/cpython/UnicodeWriteClients.v)
links the generated `client_write` both to this contract and directly
to the successful store on a mutable object.

[UnicodeWriteSites](../implementations/cpython/UnicodeWriteSites.v)
supplies all four reporters from the fixed ASCII messages. A rejection
before the bounds check invokes the extracted
[`PyErr_BadArgument`](cpython-diagnostics.md#reporting-an-invalid-argument).
The remaining calls use `PyErr_SetString`. Each path needs the message
class and literal, a thread and the corresponding decoding, installation
and cleanup resources. The setter may itself fail. The model must allow
the resulting error and retain the original storage view.

[UnicodePrivate](../implementations/cpython/UnicodePrivate.v)
turns the payload returned by the allocator into a row of unknown
units. [UnicodeBlank](../implementations/cpython/UnicodeBlank.v)
divides its bytes into aligned writable cells and keeps the terminator
outside this array. [UnicodeCells](../implementations/cpython/UnicodeCells.v)
handles both first writes and overwrites. Once every cell is known,
publication recovers the read row while retaining the type, count and
hash information. No initial value for an unfilled unit is needed.

## Filling a fresh string

[UnicodeFill](../implementations/cpython/UnicodeFill.v) uses the
generated [`client_fill_read`](../examples/string_mutation/string_mutation.c)
loop with the extracted write and read functions. The invariant
preserves the original suffix, which may contain unknown units. Each
successful store extends the initialized prefix by one. Publication
precedes the indexed read, so a read miss gives the reporting service
the whole initialized string. For a valid index the result is the
repeated character and the caller retains a readable row.

[UnicodeAllocateFill](../implementations/cpython/UnicodeAllocateFill.v)
precedes the client with a call to `PyUnicode_New` using that character
as the requested maximum. This call is on the runtime side of the
Limited API boundary. Allocation failure returns the original type
count and the error resources. On success the caller retains the
allocation ticket, terminated record, counts and read row. In
particular, the proof needs no assumption about zeroed memory or
the behavior of individual writes and reads. The object allocator
callback, tracer or memory-error services and function table entries
are still premises. The [native tests](../examples/string_mutation/check_string_mutation.py)
start with a uniquely held string created through the Limited API.
They exercise all four classes, failed writes and invalid read indices.

[UnicodeFillDiagnostic](../implementations/cpython/UnicodeFillDiagnostic.v)
separates the two failure states. A value too wide for a nonempty
mutable string fails at the first store and retains the original
mutable row. An invalid read index after successful writes leaves
the whole initialized row intact. Each proof uses only its selected
diagnostic. [UnicodeFillApi](../implementations/cpython/UnicodeFillApi.v)
links the general loop theorem through the API loans and all four
reporters. Where the two operations share an index error string,
class symbol and setter, that proof uses one reporting site. The
other theorems have no assumption that the compiler pools literals.

## Comparing two constructors

The limited-API client [client_ascii_identity](../examples/text/text.c)
decodes one explicitly sized byte and constructs a character from its
ordinal. It compares the objects with the exported `Py_Is`, releasing
the two temporary references in reverse order. Each C frame owns one
temporary. The [generated client proof](../examples/text/Proof.v)
checks both NULL branches, including cleanup if only the first call
succeeds.

[ByteIdentity](../examples/text/ByteIdentity.v) proves the client
against the API contracts. A successful comparison reports the identity
of the objects before cleanup. Their contents alone do not establish
identity. Either constructor may fail. The trace preserves the pending
exception during cleanup and allows the releases to change the heap.
A single byte above 127 is invalid as a complete UTF-8 input.
Under a strict handler the decoder alone suffices to prove the early
failure, without contracts for any of the other calls.

[CharacterIdentity](../implementations/cpython/CharacterIdentity.v)
specializes the same client to CPython. On every ASCII byte, including
zero, the stateful decoder and ordinal worker both reach the same
`get_latin1_char` entry. Under a live cached object and its saturated
count share the result is exactly one. The generated comparison calls
the translated `Py_Is`. [CachedTemporary](../implementations/cpython/CachedTemporary.v)
acquires two logical roots and discharges them separately.
[SaturatedRelease](../implementations/cpython/SaturatedRelease.v)
uses the translated `Py_DecRef` chain and the verified sign-bit helper
described in [reference counts](reference-counts.md). It combines
the low and upper words for the read and rules out a zero-count
deallocation by agreement with the retained low-word share. The
postcondition restores the share and runtime. The theorem
`cached_comparison_post` embeds this outcome into the API trace
when the text model associates the selected cache entry with that byte.
The native tests exercise all 128 cache hits and representative
non-ASCII failures.

The [UCS4 transfer proofs](cpython-ucs4.md) use this representation for
both output APIs. On ASCII inputs of at least two bytes the linked
stateful decoder supplies the entire source loan for the transfer.
