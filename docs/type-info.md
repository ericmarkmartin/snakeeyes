# Type metadata and extension storage

[Runtime/TypeInfo.v](../theories/Runtime/TypeInfo.v) reuses the call model's
type and subtype facts and the module model's definition and state fields.
Clients supply a ready type and its effective method resolution order.
These queries do not compute a new inheritance order.

* `PyType_GetSlot` accepts public slot IDs from 1 through 81 on the
  target. A valid slot can be empty with no error. An out-of-range ID
  takes the bad-argument path.
* `PyType_GetModule` returns the module directly associated with a heap
  type. A static type or an unassociated heap type causes an error.
  `PyType_GetModuleState` follows that direct lookup. It can return NULL
  successfully if the associated module has no native state.
* `PyType_GetModuleByDef` checks the class itself and then scans its
  MRO, skipping static types and comparing definition pointer identities.
  `first_in_order` shows which definition wins after a prefix of misses.
* `PyType_Modified` is a no-op for a zero version. Invalidation of a
  nonzero tag includes subclass traversal and any watcher callbacks.
  The contract requires a mutable type and uses a separate stability
  condition for conclusions about all subclasses. `PyType_ClearCache`
  clears cached entries and returns the preceding unsigned version tag.
  Clearing cache entries does not clear every type's own version.

[The shared observation protocol](../theories/Iris/Observation.v) checks
the result in the world left by the call. `observe_unary` proves agreement
with the ordinary unary contract when the binding returns the logical
result directly. The [promotion rule](../theories/CAPI/Observation.v)
uses `Py_XNewRef` to turn a current borrow into an owned reference, or to
preserve an error with a null result. `wp_type_module_ref` proves this
for the [generated client](../examples/type_info/Proof.v).

## Negative basicsize

`PyType_GetTypeDataSize` and `PyObject_GetTypeData` require a class built
with a negative basic size. The caller must also establish that the
instance belongs to this class or a subclass. The target rounds the base
size and the requested extension size up separately to multiples of 16.
The representation is assumed to fit the runtime allocation and signed
size range. The native adapter checks the target's maximum alignment.

`data_contains` proves that every requested byte lies beyond the base
and inside the rounded allocation. The data pointer alone gives no
right to read or write a byte. `wp_data_initial` supplies a separate
fractional share of the first byte and gets that share back after
dereferencing the pointer. The tests allocate 17 requested bytes,
observe 32 usable bytes and exercise the inherited layout.
