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

## Integer hashing

The `longhash` generator mode extracts `long_hash` from
`Objects/longobject.c`. It keeps the unmodified preprocessed source at
the end of `LongHashCode.v`. The two generated functions share two
normalizations. The pre-decrement becomes a subtraction and test at
the top of each iteration, including the last test at `-1`. Each
constant conversion of `-1` and `-2` to `Py_uhash_t` becomes its exact
unsigned word. The generator checks these constants, the C signatures,
digit width and field layout against the pinned headers and the projected
translation unit.

[LongHash.v](../implementations/cpython/LongHash.v) exposes separate
theorems for the generated bodies.

* `wp_long_hash_numeric` proves `impl_long_hash` with the original
  variable casts, `_PyLong_CompactValue` and `_PyLong_NonCompactSign`.
  The premise `0 <= digit_sign tag` keeps each conversion within the
  destination range required by Caesium.
* `wp_snakeeyes_long_hash` proves `impl_snakeeyes_long_hash` for either
  sign. It uses the [integer conversion](cpython.md#integer-conversion)
  specializations of the two sign helpers. The compact value enters
  the accumulator through `snakeeyes_word`. The loop's sign is widened
  from signed 32 bits to signed 64 bits before the same helper converts
  it. Both returns use `snakeeyes_signed`.

These two additional helpers read the same eight bytes of their stack
argument through the corresponding unsigned or signed type.
[LongHashBits.v](../implementations/cpython/LongHashBits.v) proves the
byte-level WPs and the two's-complement decode for every signed 64-bit
input. For a word with bit 63 set the signed value is the word minus
2⁶⁴. The ordinary Caesium cast has no applicable rule there, or when
converting a negative value to unsigned. The generator compares optimized
native object code against the extracted body after normalization and
again after adding the word views. The comparison is a regression check
on the pinned compiler and target. Compiler correctness and correspondence
between the projected C and native CPython remain assumptions.

[LongHashLoop.v](../implementations/cpython/LongHashLoop.v) scans the
same [borrowed digits](../implementations/cpython/LongFields.v) as the
conversion. The accumulator represents the exact prefix modulo
`M = 2^61 - 1`. [LongHashValue.v](../implementations/cpython/LongHashValue.v)
proves that the 64-bit left shift may wrap safely. The mask keeps
precisely the low 31 bits shifted by 30 and the right shift supplies
the high 30 bits. This rotation implements multiplication by `2^30`
modulo `M`. Adding a digit produces a value below `2*M`, so it fits
in an unsigned word and at most one subtraction is needed. Multiplication
by the sign takes place modulo 2⁶⁴. Its mathematical signed result has
magnitude below `M`. Both paths replace the word representing `-1`
with the word for `-2` before the return. There is no bound on the
mathematical payload beyond the supplied encoding and memory. The tag
stores the digit count in its upper 61 bits, so the loop counter and
the last decrement fit signed 64 bits.

[LongHashClients.v](../implementations/cpython/LongHashClients.v)
connects the generated C client through `PyObject_Hash` to the selected
integer slot and restores the type, slot and digits. The five-digit
example hashes `-((2^60-1)*(2^61-1)+1)` to `-2`, exercising a wrapping
rotation, subtraction and sentinel replacement. The profile-level
`builtin_integer_handler` requires a known integer payload on reachable
built-in calls and the 64-bit hash domain.

## Overflow in a Python callback

[LongHashRecovery.v](../implementations/cpython/LongHashRecovery.v)
supplies the static call used by `HashFallback` from the surviving
object's integer representation. The important access is
`PyLong_Type.tp_hash`, even for a subclass with an unrelated hash slot.

[LongHashCounts.v](../implementations/cpython/LongHashCounts.v) gives a
counted implementation of the result checks in `slot_tp_hash`. The
method result keeps its owned root during conversion and exception
cleanup. Both successful and failed casts restore that root. On failure,
`PyErr_Occurred` reads the class of the pending exception and
`PyErr_Clear` clears the indicator before dropping the exception's
reference. The proof looks up the surviving result again in the new heap.
It requires preservation of its integer payload across construction
and cleanup of the overflow exception. An immutable mapping from object
identity to integer provides one witness. The method result and exception
instance share the same release implementation and finalization relation.

The counted theorem assumes function-table bindings, the concrete
representation and contracts for `PyErr_SetString`, wrong-result type
reporting and final deallocation. Lookup and invocation of the Python
method are separate from these checks. No correctness contract for
`long_hash`, `PyLong_AsSsize_t`, `PyErr_Occurred`, `PyErr_Clear` or the
return-value decrement is required by `counted_hash_finish`.

[HashLink.wp_hash_link](../implementations/cpython/HashLink.v) derives
the full hash API contract for a profile containing both a Python
method and the built-in integer slot. `hash_method_entry_parts`
separates the method lookup and invocation from validation, so
`counted_hash_finish` can supply the latter. The profile still supplies
type preparation, its heap access predicates and contracts for native
slots.
