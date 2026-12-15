# Item lookup through mapping proxies

A key whose hash raises a subclass of `KeyError` distinguishes an exact
dictionary from a proxy over that very dictionary. The two entries can
execute precisely the same callback and expose different results.

| API | Exact dictionary | Proxy over the dictionary |
| --- | --- | --- |
| `PyObject_GetItem` | NULL, same exception pending | NULL, same exception pending |
| `PyMapping_GetOptionalItem` | −1, NULL, same exception pending | 0, NULL, exception cleared |
| `PyMapping_HasKeyWithError` | −1, same exception pending | 0, exception cleared |
| `PyMapping_HasKey` | 0, reports the error as unraisable | 0, skips reporting |

In CPython 3.13.15, `Objects/abstract.c` sends an exact dictionary straight
to `PyDict_GetItemRef` for optional lookup. Every other receiver goes through
`PyObject_GetItem` and an outer `KeyError` filter. The proxy slot
`mappingproxy_getitem` in `Objects/descrobject.c` calls `PyObject_GetItem`
on its source. The ordinary `dict_subscript` in `Objects/dictobject.c`
propagates callback errors and creates a `KeyError` on a normal miss.
Dictionary subclasses may implement `__missing__`.

## Contract layers

* `Runtime/RequiredItem.v` uses one exact dictionary probe for direct
  lookup and ordinary subscripting. The latter runs a configurable
  exception constructor only on absence. `callback_key_error` derives
  both optional outcomes from a single effect of the probe. It retains
  the world produced by the callback and allows clearing to change it
  again. Non-exact receivers delegate to the supplied lookup model.
* `Runtime/ProxyLookup.v` redirects one layer of item access. The
  supplied inner model handles the source, including any nested proxy.
  The outer receiver determines whether direct optional lookup applies.
  Attribute lookup continues to operate on the original object.
* The corresponding Iris modules implement this dispatch and its loan
  protocol. `capture` obtains the source once and gives the getter a loan.
  The restoring wand recovers the caller's receiver after either outcome.
  A successful result carries its own root even when it aliases the key.
  `RealizeFilter.v` and `RealizeLookup.v` show that error tests, clearing,
  ownership release and reporting compose from realizable bindings.
* `examples/lookup/Proxy.v` specializes the generated C wrappers. The
  optional client ignores the status and returns the initialized output
  pointer. `wp_callback_optional` therefore distinguishes the two NULL
  results by the indicator and by the post-cleanup world. The checked and
  reporting clients use the same proxy rule. The API entries remain
  assumptions of these C proofs.

The native regression in `examples/lookup/check_lookup.py` mutates the
backing dictionary inside hashing and checks one callback per operation.
It checks exception identity, notification count, nonmatching failures,
refcounts, visibility after deletion, and a subclass that supplies a value
from `__missing__`. [Proxy storage](graph-proxy.md) describes the separate
graph rules for creation, source liveness and reclamation.
