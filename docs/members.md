# Member access

The [clients](../examples/members/Proof.v) call `PyMember_GetOne` and
`PyMember_SetOne` directly. These calls use a base address and a
[member definition](descriptors.md). A descriptor's type check and
optional read audit happen before the direct operation.

## Storage and ownership

The [Iris contracts](../theories/Iris/Members.v) take a storage
permission, a shared definition and a clear exception indicator.
The permission describes the selected field in the current world.
The binding must establish a valid offset, extent, alignment, field
type and lifetime, including across callbacks. A missing
`Py_T_OBJECT_EX` read also needs a real object header for the error
message. A live object reference by itself does not give permission to
interpret arbitrary bytes as a member.

The [runtime rules](../theories/Runtime/Members.v) reject relative
offsets first. A read-only flag rejects all writes including deletion.
The setter borrows its value. A null argument requests deletion.
Python's `None` is a regular non-null input.

Object reads return a new reference. The legacy object code maps an
empty slot to Python's `None` and permits repeated deletion. The strict
code raises an attribute error when reading or deleting an empty slot.
A replacement installs a reference to the new value before dropping the
previous one. The finalizer may replace the field again. The composed
client `client_set_get` reads the resulting field after a successful
write. On a failed write it returns null with the exception still set.

The [heap proof](../theories/Iris/MemberStorage.v) stores object
fields by offset and tracks their strong edges, including repeated
values. A read with fractional evidence can promote the edge to a
caller root. Updating requires the complete record. It preserves the
caller's input root, returns the old reference for release and proves
other offsets unchanged at this point. No distinctness between old and
new objects is required. The [descriptor specialization](../theories/Runtime/MemberDispatch.v)
uses these same operations for audited reads and replacement.

## Fields after failure

The [format table](../theories/Runtime/MemberType.v) covers the member
codes in the pinned headers for the LP64 build with signed `char`.
Conversion and storage have different failure points.

* `long`, `long long` and `Py_ssize_t` store the conversion result
  before checking for an exception. The latter requires an integer
  even when a non-integer has an index method. The [C binding](../theories/CAPI/Members.v)
  supplies a concrete permission for an isolated `long` at offset zero.
  `wp_read_back` proves the client's physical load reads the converted
  value on success and -1 on failure. A successful conversion can also
  produce -1.
* Narrower integer fields perform conversion before assignment, then
  issue a possible truncation warning. Promoting the warning to an
  exception does not roll back the store. Unsigned word conversions
  accept negative values in the signed range and warn after the cast.
* The single-precision path checks conversion before writing. The
  double path stores the error sentinel on conversion failure. Floating
  values and rounding remain opaque.
* A character write requires a one-byte UTF-8 representation, including
  a possible zero byte. String fields allow reads only. Boolean fields
  require a boolean, while reads interpret any nonzero byte as true.

The [native checks](../examples/members/check_members.py) exercise the
code table, warnings, integer overflow, an invalid UTF-8 byte and a
Python finalizer which inspects and then overwrites its replacement.
These are API-level client proofs. The setter implementation in
`Python/structmember.c` is the reference for the operation ordering.
