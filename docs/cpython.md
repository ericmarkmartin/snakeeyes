# CPython implementation proofs

The [identity proofs](../implementations/cpython/Identity.v) connect four
exported CPython functions to their [Iris contracts](../theories/CAPI/Constants.v).
They also connect each function to its [C client](../examples/constants/constants.c).
Each theorem applies to calls with valid borrowed object arguments. The
result is the C integer 1 for identical objects and 0 otherwise. The
interpreter world and the exception indicator, including any pending
exception, are preserved.

| CPython export | Implementation proof | Linked client proof |
| --- | --- | --- |
| `Py_Is` | `wp_Py_Is` | `wp_linked_identity` |
| `Py_IsNone` | `wp_Py_IsSingleton IsNone` | `wp_linked_singleton IsNone` |
| `Py_IsTrue` | `wp_Py_IsSingleton IsTrue` | `wp_linked_singleton IsTrue` |
| `Py_IsFalse` | `wp_Py_IsSingleton IsFalse` | `wp_linked_singleton IsFalse` |

## Memory and linking

`wp_Py_Is` proves pointer equality implements abstract identity. Two facts
about the current heap suffice.

- `live_allocations` supplies Caesium bounds and allocation liveness at
  every live object's address.
- `separate_addresses` says simultaneously live objects at the same
  numeric address have the same identity. An address may be reused
  after an object dies.

The `object_heap` example establishes both facts from exclusive ownership
of the first byte of each live object. The contents of the byte are
arbitrary. The proof uses the byte to establish ownership and never
reads it. Both arguments may refer to the same object. A separate frame
can carry the rest of the heap and interpreter state.

`wp_identity_on_heap` and `wp_singleton_on_heap` give the linked client
theorems for this representation. They require Caesium function table
entries for the generated bodies. Each singleton test additionally needs
`singleton_address`, which binds its CPython global to the corresponding
live abstract object throughout the interpreter's lifetime. The proofs
check the boolean pointer casts and the internal call to `Py_Is`.
Linking the native binary and initializing these globals remain outside
the proof.

## From CPython source to Caesium

The [generator](../scripts/generate-cpython) preprocesses `Objects/object.c`
from the flake's pinned CPython archive with `Py_BUILD_CORE`, `NDEBUG`,
the internal headers and the target's `pyconfig.h`. This expands singleton
macros as CPython sees them. Selecting the Limited API beforehand would
change those expansions.

Cerberus cannot process all the internal headers. The generator extracts
one expanded definition per export, imports public declarations from the
3.13 Limited API and disables the corresponding function-like macros.
It checks the reduced translation unit with the native C compiler and
compares the definitions after a second preprocessing pass. The same
[RefinedC pipeline](../scripts/generate-length) used for clients then
produces `implementations/cpython/IdentityCode.v`.

Rocq checks the generated Caesium terms. Extraction, preprocessing,
the C frontend and the target ABI are trusted. Other functions emitted
from headers are outside the scope of these theorems.

Run `nix flake check` to regenerate and check the proofs. To inspect the
generated code locally, run `nix develop -c scripts/generate-cpython`.
The dev shell sets `SNAKEEYES_CPYTHON_SOURCE` to the pinned archive.
