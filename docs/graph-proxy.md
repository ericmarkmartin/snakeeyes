# Mapping proxy allocation and lifetime

`Runtime/GraphProxy.v` specializes `PyDictProxy_New`. It checks the
mapping slot and excludes lists and tuples, including subclasses. A user
mapping can pass without a dictionary payload. Construction does not call
`__getitem__`. The predicate mirrors `mappingproxy_check_mapping` in
CPython 3.13.15 `Objects/descrobject.c`.

The successful result is a fresh object. Its one payload edge points to
the original mapping. A pure observation of a dictionary-backed proxy
therefore reads the current dictionary cells. User-defined subscript
handlers need their own dispatch contracts. The storage observation does
not authorize bypassing such handlers.

## Construction

`Iris/GraphExtension.v` implements installation and retirement of an
ordinary record outside the sequence and dictionary payload tables.
`Iris/DictionaryCount.v` carries the exact multiset of caller and runtime
roots through a dictionary read, with the pending exception accounted for
separately.

`Iris/GraphProxy.v` uses these resources to implement the shared
`generic_proxy_spec`. A successful reply issues an owned reference. An
invalid mapping installs the reserved `TypeError`. A valid request with
no room left installs the reserved `MemoryError`. This bounded profile
has one available identity and no address reuse after retirement. It
assumes that allocation and error construction do not invoke callbacks.
The general proxy contract retains its abstract allocation relation.

`examples/dict_walk/Proxy.v` derives success and both failures for the
generated C client. The C postcondition includes the fresh handle and the
identity of the pending error on a null return.

## Mutation and release

`Iris/ProxyExample.v` begins with the sparse dictionary from the
[keyword example](keyword-check.md) and a checked root multiset.
The dictionary owner deletes a self-reference. Two observations through
the same proxy return the two different live projections. The second
observation follows the caller's release of its dictionary root. The proof
checks that the dictionary is absent from the roots and still appears in
the graph's mark set.

The next construction exhausts the allocator. The caller then drops its
last proxy root and reclaims the isolated record while the allocation
error remains pending. This step requires evidence of no remaining root,
including the exception indicator, and no incoming edge from a different
record. The source remains allocated under deferred collection.

The native checks exercise a weakly observed dictionary, a nested proxy
over a user mapping and rejected list and tuple subclasses. They exercise
the installed CPython allocator under normal operation. The bounded
allocator's exhaustion branch is checked in Rocq.
