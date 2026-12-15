# Codec registry

The [registry model](../theories/Runtime/CodecRegistry.v) covers all
13 registry functions in the Limited API. The [Iris contracts](../theories/Iris/CodecRegistry.v)
abstract over object handles and byte-string arguments. The
[C binding](../theories/CAPI/CodecRegistry.v) supplies terminated strings,
integer return codes, optional arguments and strong result references.
The six built-in handlers have [separate rules](codec-errors.md).

## Lookup and re-entry

Encoding names become lowercase ASCII keys. Dots survive, runs of other
punctuation collapse to one underscore, and leading and trailing punctuation
disappear. Error handler names use exact UTF-8 keys. A C `NULL` passed to
`PyCodec_LookupError` selects `strict`.

A successful encoding lookup obtains a four-element descriptor from the
cache or from a search function. Search snapshots the initial length of
the path and reads each entry from the current path. A callback can add
or remove entries before the next step. Python `None` requests another
search step. A malformed descriptor or exception ends the search.

Unregistration uses identity and removes the first occurrence. An absent
function leaves the cache intact. Removing a function clears the cache
before its old contents can run finalizers. The same ordering matters for
error handlers. The [install client](../examples/registry/registry.c)
registers a handler, checks the status and looks it up on success.
[Its proof](../examples/registry/Proof.v) gives the exact identity for a
previously unused name. The [native regression](../examples/registry/check_registry.py)
also exercises an old handler whose finalizer replaces the new registration.

## Conversions

`PyCodec_KnownEncoding` clears every failed lookup, including exceptions
from callback code. A zero result can therefore hide a failed search
function. Encoding and decoding propagate errors. Successful conversion
requires a pair and returns a strong reference to its first element.
CPython does not check the second element. The stream and incremental
APIs call their factories with the error policy argument omitted for
C `NULL`. An incremental factory is obtained by attribute lookup, which
can execute Python code.

The model assumes an initialized registry and sequential calls with
possible re-entry. Callback behavior, allocation, error notes and cleanup
effects are parameters. The rules constrain their order and visible
results.
