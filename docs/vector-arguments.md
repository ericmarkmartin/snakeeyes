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
