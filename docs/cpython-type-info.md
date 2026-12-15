# CPython type data and slot lookup

The [extractor](../scripts/generate-cpython-runtime) reads the pinned
CPython 3.13.15 `Objects/typeobject.c`. The proofs link the resulting
Caesium functions to [the generated clients](../examples/type_info/)
through the [type information contracts](../theories/CAPI/TypeInfo.v).

## Per-instance storage

The `typedata` mode extracts `_align_up`, `PyObject_GetTypeData` and
`PyType_GetTypeDataSize`. On this target the alignment of `max_align_t`
is 16. [TypeAlignment.v](../implementations/cpython/TypeAlignment.v)
proves that the signed bit-mask calculation yields the padded size.
The precondition leaves room for the actual intermediate addition of
16 before subtracting one.

[TypeFields.v](../implementations/cpython/TypeFields.v) reads `tp_base`
at byte 256 and `tp_basicsize` at byte 32. A class with a reserved
extension has total size equal to the sum of the separately padded
base and requested sizes. The computed pointer stays within the
instance allocation. [TypeExtent.v](../implementations/cpython/TypeExtent.v)
also verifies the clamp to zero when a nonnegative total is smaller
than the padded base.

[TypeData.v](../implementations/cpython/TypeData.v) exposes the class
fields and instance bounds as representation obligations. Both
operations preserve an existing exception.
[TypeDataProfile.v](../implementations/cpython/TypeDataProfile.v)
supplies these obligations from fixed class declarations, enclosing
allocation sizes and fractional field permissions. `wp_size_profile`
returns the padded extension size. `wp_initial_profile` follows a
client's load of the first extension byte. That load takes and returns
its own read permission.

## Stable ABI slot numbers

The `typeslot` mode extracts `PyType_GetSlot` and the declaration and
initializer of CPython's private `pyslot_offsets` table. A native probe
checks all 81 slot numbers, the unused row zero, the two signed shorts
in each four-byte row, pointer widths, alignment and the types of
nested method-table pointers. It evaluates the initializer to emit
`cp_slot_offsets` with each parent and child byte offset. The table is
an external symbol in the translated function.
[SlotTable.v](../implementations/cpython/SlotTable.v) requires fractional
read permissions for the two actual fields of each row, with exactly
these values. The probe and representation link the table to the body.
Static initialization and linking remain outside the proof.

[SlotFrame.v](../implementations/cpython/SlotFrame.v) verifies the
array-length calculation and both signed comparisons.
[SlotLookup.v](../implementations/cpython/SlotLookup.v) follows the
selected parent pointer. A null parent returns immediately. For a
non-null parent, a child offset of `-1` selects the parent itself.
Other offsets select a second pointer, which can also be null.

[TypeSlot.v](../implementations/cpython/TypeSlot.v) proves `slot_api`
under a field representation and a contract for the invalid-index
call to `_PyErr_BadInternalCall("Objects/typeobject.c", 4934)`. This
path returns null with an exception. An empty valid slot returns null
with no exception. The result conveys the address without granting
permission to call a function or dereference a data pointer.

[SlotProfile.v](../implementations/cpython/SlotProfile.v) supplies
the field representation from a fixed class profile and links the
generated client. Two specializations use only the selected fields
and require no exception helper on their valid inputs.

* `wp_length_slot` uses the same sequence and mapping method tables
  as [size dispatch](../implementations/cpython/SizeDispatch.v).
  Slots 45 and 4 follow the table pointers at offsets 104 and 112
  and read the first entry if present.
* `wp_call_slot` reads slot 50 directly at offset 128 using the
  `tp_call` field from [PyCallable_Check](../implementations/cpython/Callable.v).

## Associated modules

The `typemodule` mode translates `PyType_GetModule`,
`PyType_GetModuleState`, `PyType_GetModuleByDef` and the interior lookup
helpers. [ModuleFields.v](../implementations/cpython/ModuleFields.v)
uses the verified `_PyType_HasFeature` to test the heap-type bit.
A heap type occupies 928 bytes with its `ht_module` at byte 888. A
56-byte module object stores its definition at byte 24 and its state
at byte 32.

[TypeModule.v](../implementations/cpython/TypeModule.v) distinguishes
a static type from a heap type with no module. On a successful lookup
the caller gets a borrowed reference.
[TypeModuleState.v](../implementations/cpython/TypeModuleState.v)
either propagates the lookup exception or reads `md_state`. A null
state on a registered module succeeds. The generated client theorem
`wp_known_module_state` in
[TypeModuleProfile.v](../implementations/cpython/TypeModuleProfile.v)
needs only a known association, registration and field permissions.
Both state cases are independent of the diagnostic helpers.

[DefinitionSearch.v](../implementations/cpython/DefinitionSearch.v)
proves CPython's private `get_module_by_def`. A static class returns
null. A heap class first checks its own module and only reads the MRO
after a miss. [DefinitionLoop.v](../implementations/cpython/DefinitionLoop.v)
proves that the loop starts at index one, skips static classes, stops
on the first match and returns null on exhaustion. These proofs reuse
the verified tuple length and element readers from subtype checking.
Each visited module exposes a registered definition, possibly null.
The caller supplies a live definition pointer.
[DefinitionGuard.v](../implementations/cpython/DefinitionGuard.v)
requires the non-null definitions to remain live, with equal numerical
addresses identifying equal locations for each comparison. A null
module suppresses the definition read entirely.

[TypeModuleByDef.v](../implementations/cpython/TypeModuleByDef.v)
links this search to the public call and the generated client.
`wp_found_module_client` specializes it to a successful match without
any error contract. For the general API, `search_access` opens and
restores the class, tuple and definition permissions. It requires the
MRO tail to agree with the runtime model, with a readable tuple
entry for each element. The class and module layout facts and pointer
lifetimes are representation obligations.

For this mode, the extractor gives two local variables in disjoint
scopes distinct names and makes two implicit null tests explicit.
It checks equality of native object code for the adapted source.
The three diagnostics call `PyErr_Format` through a checked
fixed-arity adapter. [ModuleError.v](../implementations/cpython/ModuleError.v)
checks the global exception cell, type name and exact format bytes.
The adapter's exception effects are explicit obligations. Variadic
argument handling and formatting remain outside the proof.

## Module accessors

The `modules` mode extracts `PyModule_GetDict`, `PyModule_GetDef`,
`PyModule_GetState` and `_PyModule_GetDict` from
`Objects/moduleobject.c`. [ModuleRead.v](../implementations/cpython/ModuleRead.v)
checks the dictionary field at byte 16 and reuses both private
field readers above. [CheckedField.v](../implementations/cpython/CheckedField.v)
proves the type guard shared with the C function getters. Exact
module instances take the short path. Subclasses can supply a
subtype proof through the existing
[family view](../implementations/cpython/SubtypeFamilies.v).

[ModuleApi.v](../implementations/cpython/ModuleApi.v) links all three
bodies to [the module clients](../examples/modules/).
The contracts require registered modules. The bad-argument and
bad-internal-call branches are unreachable under that precondition.
The operations preserve an existing exception. The dictionary result
is borrowed and the two private pointers may independently be null.
[ModuleProfile.v](../implementations/cpython/ModuleProfile.v)
supplies the access obligations from a fixed registry, dictionary
liveness and the three measured object fields.

[ModuleStateClients.v](../implementations/cpython/ModuleStateClients.v)
runs both state clients on the same module. `wp_same_module_state`
proves equality of the returned locations, including the null case.
The two calls use the same `md_state` permission in sequence.
