# Vector arguments and borrowed receivers

The [vectorcall protocol](https://docs.python.org/3.13/c-api/call.html#the-vectorcall-protocol)
passes positional arguments, followed by keyword values, in a single
array. A separate tuple holds the corresponding names. The positional
count excludes keyword values.

[Runtime/VectorArguments.v](../theories/Runtime/VectorArguments.v) represents
a call by its positional list and ordered keyword pairs. `decode_vector`
checks the lengths before splitting the array. `decoded_exactly` proves
both directions of the correspondence, and `keyword_position` locates a
keyword's value in the array. `valid_vector` checks the supplied name
tuple, live values and unique keyword keys. The runtime supplies a
recognizer for admissible strings and their equality keys. Distinct
logical objects with equal keys cannot stand for two distinct keywords.

## Lifetimes across callbacks

[Iris/RootList.v](../theories/Iris/RootList.v) proves acquisition,
retention and release for arbitrary lists of object roots. Each occurrence
counts independently, including repeated arguments.
[Iris/VectorArguments.v](../theories/Iris/VectorArguments.v) applies these
rules to the values, the names tuple and each name. They are logical
liveness obligations. They require no copying of an argument array and
prescribe no reference count operations.

`run_vector_guarded` recovers the array resource and proves all captured
identities live in the resulting heap, including after an exception.
A callback can change object state. Names and tuple contents are
validated at entry. A successful result has its own root even if it
aliases an argument. In `aliased_keyword_result` the positional value,
keyword name and keyword value denote one object. After returning the
keyword value and retiring the names tuple, precisely one root remains.

`implement_positional_target` derives the [existing method call
contract](../theories/Iris/Methods.v) for by-value argument lists.
Packing a concrete array remains the responsibility of the binding.

## Temporary receiver slot

[Iris/VectorPrefix.v](../theories/Iris/VectorPrefix.v) accounts for the
extra writable cell that a caller may provide. The meaning of the
permission depends on the entry point.

| Entry or forwarding decision | Writable prefix available to the next call |
| --- | --- |
| Direct vectorcall with the offset flag | The cell immediately before the values |
| Method call forwarding the receiver as an explicit argument | None |
| Method call skipping the receiver with the offset flag | The original receiver cell |
| Method call skipping the receiver without the flag | None |

The two method routes match [CPython's handling of the receiver](https://github.com/python/cpython/blob/v3.13.15/Objects/call.c#L830-L860).
For a [bound method](https://github.com/python/cpython/blob/v3.13.15/Objects/classobject.c#L44-L66),
`run_bound_prefix` saves the previous contents, places the receiver
before the values and transfers the whole array to the nested call.
It restores the saved contents on success and error. The previous
representation can be opaque and conveys no object root.

`logical_exchange_spec` realizes the exchange operation with two
fractional permissions on a ghost cell. `nested_prefix_error` uses
the same cell twice and restores the original contents after an inner
failure. A machine binding must prove the actual load and stores,
array bounds and decoding of the positional count and flag.

## Limited API clients

[VectorCall.v](../theories/Runtime/VectorCall.v) uses the method model
for positional calls and adds an invocation relation for keywords.
`PyObject_Vectorcall` allows the ordinary call slot as a fallback.
`PyObject_VectorcallMethod` first looks up the requested name on the
receiver in the first cell. The supplied positional count includes that
receiver. `known_target` gives the exact forwarded argument list under
deterministic lookup evidence. Lookup failure skips the call and
the release of the lookup result. A successful lookup has a matching
release on either call outcome.

The [shared contract](../theories/Iris/VectorCall.v) takes a frame whose
representation depends on the binding. `rooted_call_equiv` proves that
the root interpretation of the direct call is equivalent to the earlier
argument-root rule. `PyVectorcall_Call` accepts a positional tuple and
optional dictionary. The rule covers a target known to use vectorcall,
so this case reuses the corresponding `PyObject_Call` contract. The
implementation can allocate or fail when unpacking keywords.

The [C binding](../theories/CAPI/VectorCall.v) supplies a pointer array,
a possibly null tuple handle, a read share and the saved pointer for a
writable cell when applicable. Array elements have their own liveness
resources. [VectorArray.v](../theories/CAPI/VectorArray.v) proves the
permission changes for both forwarding decisions. A method call with
the offset bit needs full ownership only of cell zero. An ordinary
call with that bit needs a writable cell at index −1 with a saved
pointer representation. The native tests also exercise null arrays
when the value count is zero and there is no writable cell.

[VectorCount.v](../theories/CAPI/VectorCount.v) proves that
`PyVectorcall_NARGS` removes the high bit while preserving every possible
positional count on the 64-bit target. [The generated-body proofs](../examples/vectorcall/Proof.v)
include the expansion of `1 | PY_VECTORCALL_ARGUMENTS_OFFSET` through the
unsigned casts, multiplication, subtraction, shift and bitwise OR. Two
clients reuse a stack parameter as the entire array. The method client
passes the receiver with no additional arguments and recovers ownership
of that cell before returning.

[Native clients](../examples/vectorcall/check_vectorcall.py) check
keyword order, aliasing, reentrant lookup and restoration on exceptions.
A [separate CPython observer](../examples/vectorcall/probe.c) tests the
offset permissions by temporarily overwriting the permitted cell. It
checks that the unbound descriptor route strips the offset flag. The
observer is outside the Limited API library and the Rocq proofs.
