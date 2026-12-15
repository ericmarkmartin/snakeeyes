# Hash dispatch in CPython

The `hash` mode of `scripts/generate-cpython-runtime` imports the functions
in `Objects/object.c` and `Objects/typeobject.c` from the pinned source.
`HashApi.wp_PyObject_Hash` proves `CAPI.Number.hash_spec` for the generated
function using the lookup and effect parameters of `Runtime.PreparedSlot`.
`HashProfile.wp_profile_hash` specializes this to `Runtime.MethodHash` and
links the actual `PyObject_HashNotImplemented` at both the disabled slot
address and the final missing-method call.

## What executes

* `HashDispatch` proves the call to `Py_TYPE`, the saved type pointer,
  the presence test and subsequent load of `tp_hash`, and the indirect
  call. It returns the field borrows before invoking the selected code.
* Only a missing slot leads to `_PyType_IsReady`. `TypeDictionary` proves
  that test, `_PyType_GetDict` and `lookup_tp_dict`. Ordinary types use
  their own `tp_dict`. Managed static types consult the interpreter's
  state for the type. The current interpreter can be obtained with
  `read_current_interp` from the verified thread and interpreter accessors.
  The lookup by `_PyStaticType_GetState` remains a separate contract.
* An unready type calls `PyType_Ready`. Its contract relates the saved
  type address to the receiver and the preparation effect. Failure
  propagates the exception and returns `-1`. Success supplies a new field
  borrow on the same type with the slot value in the resulting world.
  The code tests that slot exactly once more. It may still be empty.
* `HashFailure` proves the unhashable diagnostic and the signed error
  sentinel. Its representation gives access to the type name, exception
  cell and literal `unhashable type: '%.200s'`. The checked fixed-shape
  adapter for `PyErr_Format` supplies the formatting and exception effect.
  `wp_unhashable_at` also permits replacing a pending exception.

The heap conditions relate live C objects to the model. The proofs
require the appropriate type and slot fields, a valid nullable dictionary
pointer when testing readiness, and the interpreter state for managed
types. The generator checks the projected layout and C signatures against
the original headers. Neither memory initialization nor the behavior of
an arbitrary callback follows from its pointer value.

## Generated clients

`HashClients.wp_cpython_hash_case` connects the generated number client to
the CPython dispatcher and the nine scenarios in `Runtime.HashOverride`.
The profile separates the Python slot, integer hash and native slot
contracts. `wp_disabled_hash_client` needs no callback or preparation
contract when the receiver's slot already points to the CPython
diagnostic. `wp_cpython_unhashable_client` covers that exported API
directly.
