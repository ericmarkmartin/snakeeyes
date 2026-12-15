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

## The Python hash slot

`HashMethodClients.wp_hash_method_case` follows an existing Python slot
from the generated C client through `PyObject_Hash`, `slot_tp_hash`,
`lookup_maybe_method` and `call_unbound_noarg`. It applies to the callback,
wrong-result, method-error, getter-error and getter-returning-None cases
in the example. `HashSlotClients.wp_hash_with_slot` instead installs this
handler in the general dispatch proof. This leaves separate contracts for
type initialization, native and integer handlers.

* `MethodLookup` proves the class lookup call and flag test. The
  `_PyType_LookupRef` contract connects the receiver's dynamic type and
  the interned name to the model's class search. A successful search
  brings back a strong descriptor reference. On the direct path,
  `Py_TPFLAGS_METHOD_DESCRIPTOR` corresponds to a target with an implicit
  receiver. Other cases read `tp_descr_get`. A getter is called with the
  descriptor, receiver and dynamic owner. `MethodGetter` proves the
  `Py_SETREF` store and release. The model's getter effect includes this
  temporary release. The direct plan here supports prepending the
  receiver. Class binding can use the getter path.
* `HashChoice` and `HashNone` distinguish a missing method, a failed
  getter and a target identical to the None singleton. In the last case
  `Py_CLEAR` stores NULL before the release. The identity test needs
  live pointers and agreement of numerical addresses with model
  identity. `MethodCall` dispatches a non-None target to the one-argument
  or zero-argument call primitive. `HashInvoke` releases the target
  before inspecting the return, preserving a pending exception.
* `HashFinish` checks the integer-subclass bit and releases a wrong
  result before setting the type error. `HashCast` and `HashCondition`
  use the contracts for `PyLong_AsSsize_t`, `PyErr_Occurred` and
  `PyErr_Clear`. The indicator is queried only on a conversion result of
  `-1`. In the overflow case `HashFallback` loads `PyLong_Type.tp_hash`
  irrespective of the result's dynamic type. It needs proof that the
  surviving integer's payload is preserved across exception cleanup
  and that the selected integer slot returns the model's reduced hash.
  `HashRemap` converts a successful `-1` to `-2` and executes the release.

The callback primitives and object-specific releases remain contracts.
The representation supplies fields, reference ownership, live pointer
comparisons, exception-class cells and literal bytes. No Python source
translation is involved.

The `hashslot` generator mode checks the nested path to the interned
`__hash__` object and each projected field against the CPython layout.
The calculated address is 39,568 bytes into `_PyRuntime`. The two
`__typeof__` expressions in each macro expansion are specialized to the
checked `PyObject *` locals. The mixed integer and pointer guard uses an
explicit comparison against NULL. A native comparison keeps the static
entry point reachable and rejects changed object code. The frontend
warns about potential nondeterminism at the guard. The emitted Caesium
expression is a short-circuit conjunction and the proof checks both
evaluation paths. The native comparison is a regression check for this
compiler and configuration.
