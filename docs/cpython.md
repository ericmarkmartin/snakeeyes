# CPython implementation proofs

SnakeEyes checks exported identity, size, truth and protocol functions
from the pinned CPython source and links them to the generated C clients. These
proofs concern calls in an initialized interpreter. The trusted boundary
includes preprocessing, source extraction, the C frontend and the target
ABI. Rocq checks the resulting Caesium programs in Iris.

## Identity

The [identity proofs](../implementations/cpython/Identity.v) connect four
exported CPython functions to their [Iris contracts](../theories/CAPI/Constants.v).
They also connect each function to its [C client](../examples/constants/constants.c).
Each theorem applies to calls with valid borrowed object arguments. The
result is the C integer 1 for identical objects and 0 otherwise. The
interpreter world and the exception indicator, including any pending
exception, are preserved.

| CPython export | Implementation proof | Linked client proof |
| --- | --- | --- |
| `Py_Is` | `wp_Py_Is` | `wp_linked_identity` |
| `Py_IsNone` | `wp_Py_IsSingleton IsNone` | `wp_linked_singleton IsNone` |
| `Py_IsTrue` | `wp_Py_IsSingleton IsTrue` | `wp_linked_singleton IsTrue` |
| `Py_IsFalse` | `wp_Py_IsSingleton IsFalse` | `wp_linked_singleton IsFalse` |

### Memory and linking

`wp_Py_Is` proves pointer equality implements abstract identity. Two facts
about the current heap suffice.

- `live_allocations` supplies Caesium bounds and allocation liveness at
  every live object's address.
- `separate_addresses` says simultaneously live objects at the same
  numeric address have the same identity. An address may be reused
  after an object dies.

The `object_heap` example establishes both facts from exclusive ownership
of the first byte of each live object. The contents of the byte are
arbitrary. The proof uses the byte to establish ownership and never
reads it. Both arguments may refer to the same object. A separate frame
can carry the rest of the heap and interpreter state.

`wp_identity_on_heap` and `wp_singleton_on_heap` give the linked client
theorems for this representation. They require Caesium function table
entries for the generated bodies. Each singleton test additionally needs
`singleton_address`, which binds its CPython global to the corresponding
live abstract object throughout the interpreter's lifetime. The proofs
check the boolean pointer casts and the internal call to `Py_Is`.
Linking the native binary and initializing these globals remain outside
the proof.

### From Objects/object.c to Caesium

The [generator](../scripts/generate-cpython) preprocesses `Objects/object.c`
from the flake's pinned CPython archive with `Py_BUILD_CORE`, `NDEBUG`,
the internal headers and the target's `pyconfig.h`. This expands singleton
macros as CPython sees them. Selecting the Limited API beforehand would
change those expansions.

Cerberus cannot process all the internal headers. The generator extracts
one expanded definition per export, imports public declarations from the
3.13 Limited API and disables the corresponding function-like macros.
It checks the reduced translation unit with the native C compiler and
compares the definitions after a second preprocessing pass. The same
[RefinedC pipeline](../scripts/generate-length) used for clients then
produces `implementations/cpython/IdentityCode.v`.

## Constant getters

[ConstantTable.v](../implementations/cpython/ConstantTable.v) proves the
unsigned bounds test and table access for the ten Python 3.13 IDs.
[Constant.v](../implementations/cpython/Constant.v) verifies
`Py_GetConstant` and `Py_GetConstantBorrowed`. On an out-of-range ID,
the error helper must accept the diagnostic filename and line from
`Objects/object.c` and set an exception.

The generator checks the pinned table's element type, extent, alignment
and identifier values. Cerberus rejects the pointer casts in the static
initializer, so the reduced unit declares the table as an external array.
These theorems assume the contents after interpreter initialization.
[ConstantClients.v](../implementations/cpython/ConstantClients.v) proves
the strong, borrowed and promoted clients using
[the same header ownership](reference-counts.md) as the release proof.
For a valid ID, testing for `True` requires no error helper and preserves
an existing pending exception.

## Size and length

The [size proofs](../implementations/cpython/Size.v) cover the following
entry points and all six [C clients](../examples/length/length.c).

| Size function | Alias | Selection rule |
| --- | --- | --- |
| `PyObject_Size` | `PyObject_Length` | Try `sq_length`, then call `PyMapping_Size` |
| `PySequence_Size` | `PySequence_Length` | Use only `sq_length` |
| `PyMapping_Size` | `PyMapping_Length` | Use only `mp_length` |

`wp_protocol_body` and `wp_PyObject_Size` prove the
[language-independent contract](../theories/Iris/Size.v) for the
Caesium binding. `wp_size_export` uses `size_spec_equiv` to recover
the [C API contract](../theories/CAPI/Size.v). `wp_linked_length`
applies that contract to each client. All start with a live receiver
and a clear exception indicator. A successful length is a nonnegative
`Py_ssize_t`. A failure returns `-1` and sets an exception.

The [dispatcher proof](../implementations/cpython/SizeDispatch.v)
checks the inline `Py_TYPE` body, the pointer reads, short-circuit
tests, indirect calls and return paths. The protocol-specific routines
inspect the other method table on failure to choose the diagnostic.
That second lookup never calls a length slot.

### From scalar length to the builtin result

[`wp_linked_builtin_len`](../implementations/cpython/BuiltinLen.v)
checks [the actual `builtin_len` body](https://github.com/python/cpython/blob/v3.13.15/Python/bltinmodule.c#L1761-L1781)
with the translated size dispatcher. On a size exception the function
returns a null pointer immediately. Otherwise it passes the bytes
of the nonnegative scalar to `PyLong_FromSsize_t` in the world left by
the length method. This constructor is a premise. It can raise or
return a new reference to an exact integer, including a cached one.
The [shared action](../theories/Runtime/Boxing.v) and
[Iris contract](../theories/Iris/Boxing.v) also support a separate
composition of size and construction bindings.

This theorem concerns calls to the identified builtin. A Python
expression with a global named `len` still needs to resolve the
callable and establish which body it will invoke. Scalar clients of
`PyObject_Size` keep their existing contract.

### What remains a premise

- The runtime exposes the receiver's `ob_type`, the relevant
  `tp_as_sequence` or `tp_as_mapping` field and the corresponding
  length slot. [Pointer-field reads](../implementations/cpython/Fields.v)
  use fractional ownership. A method can be absent because the table
  pointer or the slot pointer is NULL.
- Each installed callback satisfies its invocation relation on the
  objects for which it is selected. The dispatcher hands the full
  runtime resource to the callback. Nested calls may change the world.
- The function table links the generated bodies, and named message
  arrays contain the original NUL-terminated format strings. The
  `type_error` helper must return NULL and establish the exception
  described by the selected diagnostic. The invalid-receiver path
  through `null_error` is unreachable under the client precondition.

For a concrete example, `wp_linked_box` proves that a call starting in
`client_length` returns 7 by traversing the generated `PyObject_Size`
and `Py_TYPE` bodies and invoking the generated `box_length` callback.
`wp_linked_mapping_box` proves the same result when the sequence
slot is missing and the callback lives in the mapping table. These
two proofs need only function table entries and memory for the fields
on the selected path. They preserve that memory.

### From Objects/abstract.c to Caesium

The [slot generator](../scripts/generate-cpython-runtime) preprocesses
`Objects/abstract.c` under the same core configuration as the identity
generator. Its reduced declarations keep the
fields needed by the selected routines and use byte arrays for unused
parts of the structs. The C compiler checks sizes,
alignment, field types and offsets against both the internal headers
and the reduced declarations. The Rocq lemma `size_layouts` checks sizes
and offsets in the generated terms.

Two source adaptations are needed for the pinned frontend. The
generator drops the three exact no-op statements that replace disabled
assertions under `NDEBUG`. It also names the diagnostic string arrays
and retains their C initializers. The proof checks the chosen array
address. Initializing its bytes is a linking obligation.

## Truth and callability

[TruthDispatch.v](../implementations/cpython/TruthDispatch.v) verifies
the `PyObject_IsTrue` body from `Objects/object.c`. It first compares
the receiver with `True`, `False` and `None`. Otherwise it checks
`nb_bool`, then `mp_length`, then `sq_length`. In particular the order
of the two length slots is reversed relative to `PyObject_Size`.
Without a selected slot the result is true.

[Truth.v](../implementations/cpython/Truth.v) proves `forwards_truth`
for this dispatcher, then applies the language-independent
`implement_truth` rule. `truth_heap` connects the current addresses and
method fields to the effective abstract slot. `truth_handlers` requires
each handler's contract only when selected. A singleton fast path
implements a constant action. A boolean callback must return 0, 1 or
the error code -1, and a length callback must satisfy the usual length
encoding. The proof covers lengths above `INT_MAX` because positive
lengths are normalized before the cast to `int`.

[TruthOps.v](../implementations/cpython/TruthOps.v) verifies that
`PyObject_Not` negates successful results and propagates errors.
`wp_linked_truth` proves the C contract for both
[clients](../examples/truth/truth.c).
[Callable.v](../implementations/cpython/Callable.v) verifies the
`PyCallable_Check` export and its [client](../examples/protocol/protocol.c).
It reads `tp_call` without invoking it, preserving the incoming
exception indicator. Its heap premise relates that field to the
`CallSlot` capability.

The slot generator imports these preprocessed bodies unchanged. The
`truth_layouts` lemma checks the generated offsets and sizes against the
same values checked by the C compiler.

## Structural protocol checks

[Protocol.v](../implementations/cpython/Protocol.v) covers all eight
[structural queries](../theories/Runtime/Protocol.v). The theorem
`wp_protocol_export` proves their [C contracts](../theories/CAPI/Protocol.v)
and `wp_linked_protocol` links them to the generated
[C clients](../examples/protocol/protocol.c). A check returns 0 or 1 and
restores the current state, including any pending exception. It does
not invoke any of the observed slots.

| Export | Implementation and selection rule |
| --- | --- |
| `PyCallable_Check` | [Callability](../implementations/cpython/Callable.v) reads `tp_call` |
| `PyMapping_Check` | [Mapping](../implementations/cpython/TableChecks.v) tests `mp_subscript` |
| `PyIndex_Check` | [Index](../implementations/cpython/TableChecks.v) calls `_PyIndex_Check` and tests `nb_index` |
| `PyObject_CheckBuffer` | [Buffer](../implementations/cpython/TableChecks.v) tests `bf_getbuffer` |
| `PyIter_Check` | [Iterator](../implementations/cpython/IteratorChecks.v) rejects both NULL and the runtime stub in `tp_iternext` |
| `PyAIter_Check` | [Async iterator](../implementations/cpython/IteratorChecks.v) applies the same exclusions to `am_anext` |
| `PySequence_Check` | [Sequence](../implementations/cpython/SequenceCheck.v) excludes dictionary subclasses before testing `sq_item` |
| `PyNumber_Check` | [Number](../implementations/cpython/NumberCheck.v) checks the numeric table and tries `nb_index`, `nb_int`, `nb_float`, then complex membership |

The [shared proof rules](../implementations/cpython/Probe.v) establish
the exact boolean results of short-circuit tests. The heap supplies
fractional access to the fields used by the selected check and relates
them to the corresponding abstract capabilities. Iterator checks use
the linked address of `_PyObject_NextNotImplemented`. The sequence proof
checks the inline `PyType_HasFeature` body, the shift `1UL << 29` and
the bitwise test of `tp_flags`. Dictionary subclasses need no sequence
table permissions.

The number proof requires that an absent numeric table rules out both
conversion slots and membership in the complex family. The final
type test is needed only when all three slots are empty.
[TypeChecks.v](../implementations/cpython/TypeChecks.v) verifies
`PyObject_TypeCheck` and `Py_IS_TYPE` using live type pointers. When
their addresses differ, `PyType_IsSubtype` must return the indicated
membership result and preserve its resources.

The slot generator imports the seven additional probes from
`Objects/abstract.c` with helper bodies from the core headers.
The frontend requires explicit null comparisons in eight mixed
pointer and integer conditions. It also requires the iterator sentinel
as a function designator without the address-of operator. The generator
checks the exact spelling and count of each edit and requires identical
native assembly for the extracted and adapted bodies under `cc -O2`.
This is a regression check. The proofs start from the generated
Caesium terms.

## Type flags and subtype checks

[Types.v](../implementations/cpython/Types.v) links the generated
`PyType_GetFlags` and `PyType_IsSubtype` clients to the extracted CPython
implementations. The former reads an unsigned `tp_flags` field.
[Subtype.v](../implementations/cpython/Subtype.v) reads `tp_mro` and
follows one of two paths.

- With a tuple, the [scan](../implementations/cpython/MroLoop.v)
  checks type pointer equality until the first hit or the end.
  The invariant pairs the current index with the remaining suffix.
  [Tuple access](../implementations/cpython/TypeOps.v) requires an
  allocation bound and read permission for each visited element,
  including those past the single declared array element. The
  [increment rule](../theories/CAPI/Ssize.v) requires a strict bound
  before adding one.
- With a null MRO, the [base chain](../implementations/cpython/BaseChain.v)
  follows `tp_base` through a finite list. Reaching the end also
  accepts `PyBaseObject_Type`.

The heap must justify the correspondence between the abstract subtype
relation and these concrete fields, along with the liveness of compared
pointers. These theorems check the lookup on an existing hierarchy.
They do not establish how the runtime constructs an MRO or updates it
when the bases change.

[SubtypeFamilies.v](../implementations/cpython/SubtypeFamilies.v)
discharges the subtype helper contracts used in numeric and set
checks. The binding supplies access to the concrete type hierarchy
during each query and recovers its resources afterwards.

## Built-in payload sizes

[Container.v](../implementations/cpython/Container.v) proves
`wp_container_export` and `wp_linked_container` for all seven
[built-in size contracts](../theories/CAPI/ContainerSize.v) and
their [clients](../examples/length/length.c). The caller supplies a
live, initialized member of the indicated family, a witness for its
current payload length and a clear exception indicator. Subclasses may
override Python's `__len__` without changing this payload measurement.

| Export | Payload field | Check on entry |
| --- | --- | --- |
| `PyList_Size` | `PyVarObject.ob_size` | List subclass flag |
| `PyTuple_Size` | `PyVarObject.ob_size` | Tuple subclass flag |
| `PyBytes_Size` | `PyVarObject.ob_size` | Bytes subclass flag |
| `PyByteArray_Size` | `PyVarObject.ob_size` | Family assumed by the API in the release build |
| `PyUnicode_GetLength` | `PyASCIIObject.length` | Unicode subclass flag |
| `PyDict_Size` | `PyDictObject.ma_used` | Non-NULL receiver and dictionary subclass flag |
| `PySet_Size` | `PySetObject.used` | Set or frozen set, including subtypes |

[Payload.v](../implementations/cpython/Payload.v) checks the scalar
field accesses and helper bodies. [FeatureSizes.v](../implementations/cpython/FeatureSizes.v)
checks the five subclass masks. [SetSize.v](../implementations/cpython/SetSize.v)
proves the exact-type comparisons and requires a `PyType_IsSubtype`
contract only on paths that reach each subtype query. The heap must
lend the readable payload field and the type evidence needed by the
selected body. The proofs return the same resources and result value.

The generator preprocesses each of the seven files in `Objects/`
separately and checks that the extracted inline definitions agree.
It removes the exact no-ops from disabled assertions, including those
inside cast macros, and names the diagnostic string literals. It checks
the real variadic `PyErr_Format` declaration and the one call in the
wrong-family branch of `PyBytes_Size`. The pinned frontend indexes the
prototype for every argument. To translate this branch the generator
adds a third parameter of type `const char *` before the ellipsis in
the frontend declaration only. It checks that the same C body compiles
to identical native assembly under `cc -O2` with both prototypes.
The proof establishes that this call is unreachable under the family
precondition. No variadic calling convention or wrong-family error
behavior is verified.

### Linking through the length slots

[BuiltinLength.v](../implementations/cpython/BuiltinLength.v) also
checks the seven built-in length callbacks. `wp_builtin_slot` gives
a handler the generic [selected contract](../theories/Iris/Contract.v)
when lookup actually selects its implementation. A subclass can
replace the slot, so a family test alone is insufficient here.

`wp_linked_builtin` follows the generated `client_length` through
`PyObject_Size` and a present sequence slot to a concrete payload
read. `wp_linked_dict_length` follows the missing sequence slot through
`PyMapping_Size` and `dict_length` to `ma_used`. These results require
the specified table entries and heap fields. The callback bodies
themselves are checked in both proofs.

## Index bounds and item cells

[IndexFields.v](../implementations/cpython/IndexFields.v) relates
abstract list and tuple contents to the family flag, stored length and
selected pointer cell. An out-of-range read requires no item storage.
The generator checks the sizes, alignments and offsets along the
`_PyRuntime` path to the list index error string.

[IndexBounds.v](../implementations/cpython/IndexBounds.v) proves the
tuple bounds test for all signed indices. The list helper uses an
unsigned comparison. `unsigned_valid_index` proves that C's conversion
modulo 2⁶⁴ followed by the comparison is equivalent to the signed
bounds test when the length is nonnegative. The pinned Caesium cast
rule requires the source integer to fit the target type. The lemma
`negative_cast_unavailable` proves that a negative index has no such
step. `wp_valid_index_nonnegative` checks the generated helper on the
remaining inputs.

[UnsignedIndex.v](../implementations/cpython/UnsignedIndex.v) supplies
a second implementation of the helper on the pinned ABI. It reads the
local index through the corresponding unsigned integer type.
`unsigned_index_bytes` proves that interpreting the same eight bytes this
way computes the modulo conversion, including the signed minimum. The
generator checks the types and representation, then compares the native
assembly for both versions with a stand-alone probe as well as the list
functions. That comparison is a build check. The Rocq proof concerns
the unsigned read and leaves the original cast rule untouched.

[IndexBorrow.v](../implementations/cpython/IndexBorrow.v) discharges
the borrowed-item contracts for `PyTuple_GetItem` and `PyList_GetItem`.
The list proof has a separate specialization for nonnegative indices
that uses the checked `valid_index` body. The generic theorem takes
the helper contract at every index. The [error proof](../implementations/cpython/IndexError.v)
computes the list message address from a bound on the enclosing
runtime allocation. It loads the exception type and calls the setter
with the expected message. Linking the globals and supplying the
`PyErr_SetString` and `PyErr_SetObject` contracts remain obligations.

[IndexStrong.v](../implementations/cpython/IndexStrong.v) checks the
`PyList_GetItemRef` body, including its null path. The success branch
requires the retain helper to supply ownership.
[IndexedClients.v](../implementations/cpython/IndexedClients.v) links the
generated API functions to the existing C clients. `wp_cpython_list_client`
uses the generated `valid_index` for borrowed and strong reads, including
past-the-end indices. `wp_cpython_read_client` allows all signed indices
with the helper assumption described above.
[UnsignedClients.v](../implementations/cpython/UnsignedClients.v)
discharges it for the target specialization and shows that both list
getters fail with the out-of-bounds error for every negative index.
The tuple promotion client
uses a separate `Py_XNewRef` contract.

## Incrementing references

The generator selects CPython's two-word `ob_refcnt_split` union view.
It checks the offset, word type, alignment and little-endian target
against the headers. It removes the GCC always-inline attribute and a
disabled statistics statement after comparing optimized native assembly.

[Increment.v](../implementations/cpython/Increment.v) proves that
`Py_INCREF` increments the low 32-bit word up to `UINT32_MAX`. At that
value the unsigned addition wraps to zero in a local variable and the
function skips the store. A fraction of the word suffices in that case.
For a smaller count the proof requires write access. This is a property
of the pinned CPython build. The logical ownership protocol is independent
of the width and encoding of its reference counts.
[ReferenceWrappers.v](../implementations/cpython/ReferenceWrappers.v)
checks the null check, pointer preservation and call forwarding in the
inline and exported wrappers.
[Retain.v](../implementations/cpython/Retain.v) derives the public
`Py_IncRef`, `Py_NewRef` and `Py_XNewRef` contracts and the internal
list retain step given access to a live object's count and an ownership
update after the physical increment. The [count representation](reference-counts.md)
discharges those requirements given the object store and its physical
reference counts.

## Current thread and exception indicator

[Thread.v](../implementations/cpython/Thread.v) checks the current-thread
helper against a read share of that thread's TLS cell. The C translation
exposes the cell as a location. The application fixes the interpreter
thread for the call. The generated `PyThreadState` has 312 bytes with
`current_exception` at offset 112. The build checks these values against
the pinned internal headers.

[Indicator.v](../implementations/cpython/Indicator.v) proves
`_PyErr_Occurred` and `PyErr_Occurred`. For a pending exception it reads
the instance's type and returns a borrowed pointer. An empty indicator
admits both representations of a null pointer in Caesium. The proof
requires a way to obtain and return the relevant field permissions from
the runtime. The generator removes disabled assertions and a compiler
placement hint. It checks the source signatures before translation.

[Raised.v](../implementations/cpython/Raised.v) connects
`PyErr_GetRaisedException` and `PyErr_SetRaisedException` to writes
of the same field. Taking the exception transfers the reference and
clears the cell. Setting an exception consumes the new reference. The
proof restores the thread's new state before calling `Py_XDECREF` on
the old value. The release contract therefore runs with the replacement
already visible to any finalizers.

[Clear.v](../implementations/cpython/Clear.v) follows `PyErr_Clear`
to the three null arguments passed to `_PyErr_Restore`. Its contract
for the latter is specific to clearing.
[ExceptionMatch.v](../implementations/cpython/ExceptionMatch.v)
checks `PyErr_ExceptionMatches` under the C API precondition that an
exception is pending. It passes the borrowed exception class to
`PyErr_GivenExceptionMatches`.
[NextHelpers.v](../implementations/cpython/NextHelpers.v) combines
the helper proofs for iteration. The premises include a class test
against `StopIteration`, access to the pending exception reference
and its class, and the release of that reference.

[ThreadCounts.v](../implementations/cpython/ThreadCounts.v) discharges
the three thread and indicator access rules with a shared count model.
The pending exception contributes a root. Moving it between the thread's
cell and a C caller transfers that root without changing the physical
count. The root also proves the instance is live for the type lookup.

[ThreadClients.v](../implementations/cpython/ThreadClients.v) links the
generated take-and-restore and clear-and-check clients to these helpers.
The first sequence calls `Py_XDECREF` with null while reinstalling the
exception. Its proof requires no deallocator contract. Clearing an
existing exception can release its last reference, so the second proof
accounts for the deallocator's effects on the heap.

### Formatting a pending exception

The [cursor client](../examples/format_alerts/format_alerts.c) calls
`PyErr_FormatV`. The [entry proof](../implementations/cpython/FormatErrorFrame.v)
reads the current thread from TLS and forwards that thread, the exception
class, format and original cursor to `_PyErr_FormatV`. Both bodies come
from [CPython's error implementation](https://github.com/python/cpython/blob/v3.13.15/Python/errors.c#L1161-L1184).
The [generator](../scripts/generate-cpython-runtime) checks the adjusted
System V `va_list` parameter types and the two forwarding uses. It compares
the generated assembly before and after replacing the adjusted cursor
type with an opaque pointer for RefinedC. Neither body reads cursor fields.

The [helper proof](../implementations/cpython/FormatError.v) verifies
the call to clear the indicator and the branch on the message pointer.
On a null result it skips the setter and decrement. On success it passes
the very same pointer to both. It returns null on either path.
[FormatErrorApi](../implementations/cpython/FormatErrorApi.v) uses that
proof to discharge the body requirement of the [shared error
protocol](../theories/Iris/MessageError.v).

[The counted client](../implementations/cpython/FormatErrorCounts.v)
uses one object graph for the incoming exception, the message and the
new exception. It follows the old reference through the clearing path
of `_PyErr_Restore` and `_PyErr_SetRaisedException`. It obtains the
comparison permission for a successful message from the post-rendering
heap. A last release of the old exception observes a clear indicator.
A last release of the message observes the new pending exception.

The theorem assumes the [Unicode formatter](format-fields.md) contract
and the contract of `_PyErr_SetObject`, including its invalid-class path.
It also requires a deallocator and a proof that its effects fit the
[error model](formatted-errors.md). The clear and message-release paths
both use the translated reference-count helpers.

### Writing a formatted message

The [Unicode stream proofs](cpython-streams.md) follow the call to
`file.write`, the UTF-8 fallback and cleanup in CPython's `sys_format`.
The caller's exception can remain live throughout a failing write.

## Exception matching

[Given.v](../implementations/cpython/Given.v) proves
`given_matches_spec` for CPython's `PyErr_GivenExceptionMatches` in
`Python/errors.c`. The C API premise supplies a valid exception class or
instance and a well-formed catch target. The target may be a single
class, an empty tuple or a nested tuple of targets. The proof covers
these inputs and preserves the exception indicator and both receiver
permissions.

[GivenFields.v](../implementations/cpython/GivenFields.v) and
[GivenClass.v](../implementations/cpython/GivenClass.v) check the type
and feature bits. For a class target the implementation replaces an
instance with its class in the local argument slot and calls
`PyType_IsSubtype`. It uses the MRO and base-chain proofs above.
For a tuple, [GivenLoop.v](../implementations/cpython/GivenLoop.v) and
[GivenTuple.v](../implementations/cpython/GivenTuple.v) follow the
`PyTuple_Size` call and direct indexed reads. The loop exits on the
first match. Its invariant bounds the signed increment by the tuple
length. Each item cell is returned before recursion. The proof relates
the per-child answers to the runtime model's flattened list of classes.

The memory premise connects object IDs to addresses and makes the
relevant headers, flag words, tuple cells and subtype information
available for temporary reads. The function table includes the
recursive function itself and its generated helpers. The generator
checks `PyTupleObject.ob_item` against the pinned headers and removes
the disabled assertion in the `PyTuple_GET_ITEM` expansion.
[GivenClients.v](../implementations/cpython/GivenClients.v) links both
matching clients. The pending-exception variant also needs a borrowed
receiver for the current exception class.

## Iterator advancement

[Next.v](../implementations/cpython/Next.v) proves the iterator contract
for `PyIter_Next`. It reads the current type and `tp_iternext`, closes
the field permissions and invokes the slot. The slot can be implemented
in Python. Its contract describes one raw result and the world after
the callback. [NextResult.v](../implementations/cpython/NextResult.v)
handles the result. On null, the implementation first checks whether
an exception is pending. It tests for a `StopIteration` subclass only
when needed and clears just a matching exception. A different error
propagates. [NextError.v](../implementations/cpython/NextError.v)
specifies those helper calls and the effects of releasing the exception.
The generator spells out the boolean test on the pointer in the
short-circuit expression and compares native assembly before and after.

[NextCounts.v](../implementations/cpython/NextCounts.v) obtains
`PyIter_Check` and the slot read from the same physical method table.
[NextClients.v](../implementations/cpython/NextClients.v) links both
the next-item client and the client that discards one item and reads
the pending error. It uses `Py_DecRef` for the yielded item and
`Py_XDECREF` when clearing a matched exception. Both use the counted
thread model.

The corollary `wp_skip_error_with_matching` uses
[`wp_given_stop`](../implementations/cpython/GivenStop.v) for the
`StopIteration` test. Both arguments are classes, so this specialization
needs their header bits and subtype data alone. It uses the generated
matcher and subtype functions without any assumption about the result
of a matching call. The remaining code obligations concern the iterator
slot and last-reference deallocation. The memory and function-table
premises still apply.

## Integer conversion

[`wp_PyLong_AsSsize_t`](../implementations/cpython/LongError.v) proves
[`as_ssize_spec`](../theories/CAPI/Integer.v) for the conversion in
`Objects/longobject.c`. A live argument supplies the header for the null
guard. Bit 24 of the class flags selects the integer family, including
subclasses. The implementation reads a compact value directly or scans
the 30-bit digits starting at the highest index.

[LongFields.v](../implementations/cpython/LongFields.v) requires bounds,
alignment and a readable fraction for each accessed word. This includes
digits beyond the statically declared `ob_digit[1]`. The proof relates
these words to the mathematical payload by
[`long_encoding`](../implementations/cpython/LongValue.v).
[LongLoop.v](../implementations/cpython/LongLoop.v) shows that each
successful iteration extends the exact magnitude. An unsigned shift
may discard high bits. In that case the C comparison detects the loss
and the mathematical value is already out of range for either sign,
regardless of the remaining digits.
[LongFinish.v](../implementations/cpython/LongFinish.v) handles the
asymmetry at the signed minimum. A magnitude of 2⁶³ succeeds exactly
when the sign is negative.

The proof reads the global exception-class pointer and passes the
corresponding NUL-terminated diagnostic to `PyErr_SetString`. The latter
is an external [error contract](../theories/CAPI/Errors.v). Its effect
allows message decoding and exception construction to fail.
[LongCounts.v](../implementations/cpython/LongCounts.v) places both
diagnostics, the class flags and the digit arrays in the counted thread
heap. It separates the diagnostic resources while the setter runs.
[LongClients.v](../implementations/cpython/LongClients.v) links the
[integer clients](../examples/integer/integer.c) to the conversion,
`PyErr_Occurred` and `PyErr_Clear`. Clearing an exception can require
last-reference deallocation. The successful `-1` probe
`wp_linked_minus_one` needs neither a setter nor error globals. It reads
an empty indicator even though the returned integer equals the C error
sentinel.

### Target-specific changes

The [generator](../scripts/generate-cpython-runtime) checks the long
object layout and digit width against CPython's internal headers.
RefinedC cannot translate pre-decrement in the loop condition. The
generator places the same signed decrement immediately before each
test, including the final test at `-1`. It also folds the unsigned
magnitude of `PY_SSIZE_T_MIN` to 2⁶³. It checks the constant against
the headers and compares optimized native object files before and after
each transformation.

Both original sign helpers subtract in an unsigned type. For a negative
integer the result is `UINT64_MAX`, whose conversion to the signed
return type falls outside Caesium's cast rule. The translation retains
the originals and adds `snakeeyes_compact_value` and
`snakeeyes_digit_sign`. The function-table premises in
[LongDispatch.v](../implementations/cpython/LongDispatch.v) bind the two
helper calls to these specializations. They cast only the low two bits
before subtracting. `digit_sign_native` proves equality under the pinned
target's two's-complement narrowing convention. The generator compares
optimized object files for standalone calls to the original and
specialized helpers. This comparison is a check at the helper boundary,
with the compiler and ABI still trusted.

## Buffer acquisition and release

[Buffer ownership](cpython-buffer.md) describes the two dispatchers,
their callback assumptions, the descriptor layout and the proof linking
the size client. The no-hook release case connects a logical export ticket
to CPython's physical reference-count update.

## Buffer geometry

[GeometryClients.v](../implementations/cpython/GeometryClients.v) links
the [layout clients](../examples/buffer_layout/Proof.v) directly to
three exports from `Objects/abstract.c`. Their API proofs require
only the indicated CPython function-table entries. In particular,
the signed-stride example reads the byte at `base - 2` using the
translated pointer computation and a separate permission for the byte.

* [BufferStrides.v](../implementations/cpython/BufferStrides.v) proves
  `PyBuffer_FillContiguousStrides` in both traversal orders. Each
  written stride is the product before multiplying by the current
  dimension. The proof checks signed intermediate products, including
  the product after the final write.
* [BufferPointer.v](../implementations/cpython/BufferPointer.v) proves
  `PyBuffer_GetPointer` for signed strides, including indirect paths.
  A nonnegative suboffset triggers a pointer load and addition. The
  path records bounds and read permissions across allocations. The
  function restores those permissions and returns the target address.
* [Contiguous.v](../implementations/cpython/Contiguous.v) proves
  `PyBuffer_IsContiguous`, `_IsCContiguous` and `_IsFortranContiguous`.
  The dispatcher rejects indirect layouts before testing order or
  length. The helpers accept zero-length views. For nonzero views,
  the total length bounds every intermediate product. Singleton axes
  impose no stride check. With implicit strides the Fortran helper
  counts axes larger than one. The proof bounds that count by the
  loop index.

[BufferColumns.v](../implementations/cpython/BufferColumns.v) gives
temporary access to descriptor arrays and restores the descriptor on
each read. This also handles a shape pointing at `len` and a stride
pointing at `itemsize` without duplicating ownership.

The `geometry` extraction checks all eleven `Py_buffer` fields,
the 80-byte layout, and the exported prototypes against the pinned
headers. It removes five disabled assertions and replaces the four
character constants with verified ASCII codes. The generator compares
optimized assembly before and after the character substitutions.
The [buffer layout contracts](buffer-layout.md) describe the separate
requirements on descriptor contents and caller memory.

## Vectorcall argument counts

[VectorCount.v](../implementations/cpython/VectorCount.v) proves
`PyVectorcall_NARGS` in `Objects/call.c` and its inline helper in
`Include/cpython/abstract.h`. For every 64-bit `size_t`, the helper
evaluates `8 * sizeof(size_t) - 1`, shifts an unsigned one, complements
it, and masks the supplied value. The proof checks the signed conversion
of the result after removing bit 63. Both functions translate without
expression changes. The only linking premises are their function-table
entries. The [count contract](../theories/CAPI/VectorCount.v) separates
that arithmetic from ownership of the optional scratch slot.
[VectorCountClients.v](../implementations/cpython/VectorCountClients.v)
links the generated client to these two functions. On a valid frame the
returned number is its positional count, and every argument and scratch
permission is preserved.

## Running the checks

Run `nix flake check` to regenerate and check the proofs. To inspect the
generated code locally, run `nix develop -c scripts/generate-examples`.
This regenerates both runtime modules and C clients.

The dev shell sets `SNAKEEYES_CPYTHON_SOURCE` to the pinned archive.
Other functions emitted from headers are outside the scope of these
theorems.

## Decrement and immortality

`ReleaseCode.v` contains the original `_Py_IsImmortal` test. The
frontend rejects an expression with pre-decrement in `Py_DECREF`.
For this nonvolatile field the generator expands it into one read,
a subtraction, a store and a test of the stored value. It checks the
exact source occurrence and compares the optimized assembly.

[Immortal.v](../implementations/cpython/Immortal.v) checks the original
signed cast for counts below 2³¹. The pinned Caesium rules cannot narrow
a larger count to a signed 32-bit integer. The generator therefore also
emits the separate helper `snakeeyes_immortal_bit`. It selects bit 31
by unsigned shifting and masking. The proof checks this code for
every 32-bit count and relates the result to signed narrowing on the
target. The generator compares native assembly with both tests,
including a standalone call. Using this helper for a high count assumes
the target's signed-narrowing convention.

[Decrement.v](../implementations/cpython/Decrement.v) requires the
entire eight-byte reference field. A mortal release stores the new
count before calling the deallocator on a zero result. The proof
makes no later access to the field on that path. An immortal count
is unchanged. [Release.v](../implementations/cpython/Release.v)
checks the public null-aware wrapper. `wp_shared_decref` uses the
original signed helper and has no deallocator premise for shared
mortal objects. The general release theorem uses the sign-bit helper
and requires an ownership update or a last-reference deallocation
proof, depending on the old count.
