# Allocating object initializers

CPython 3.13.15 marks `_PyObject_New` and `_PyObject_NewVar`
as ABI-only entries behind C allocation macros. The `objectnew`
generator extracts both functions from `Objects/object.c` with their
original control flow and checks their signatures and helper prototypes.
The implementation WPs cover these entries independently of which
macros are visible to a Limited API client.

`ObjectNewBody` follows the extent helper, the object-domain malloc
call, the cast and the null check. Both return paths share the actual
initialization proof from `InitWrapper`. The public initializer takes
an allocation as an argument. These allocating entries instead store
the result of `PyObject_Malloc` in a local variable before reaching the
same guard.

`ObjectNewMemory` splits a successful uninitialized block into a
header and its entire remaining extent, preserving the allocation
ticket, alignment and bounds. The header proof runs
`_PyObject_Init` or `_PyObject_InitVar`, increments the type count,
and writes an initial reference count of one under the disabled tracer
premise. The payload stays uninitialized. On allocation failure the
only required continuation is the call to `PyErr_NoMemory`.

`ObjectNew` specializes the size read to the checked fields of a type.
The fixed case needs room for the 16-byte header. The variable case
needs room for a 24-byte header and uses the actual item count,
rounded up to eight-byte alignment. It shares the extent arithmetic
with the GC allocator. The allocation contracts assume a correctly
aligned object-domain allocator, suitable types, and the indicated
error reporter. They add no GC prefix, tracking or automatic clearing
of the remainder.

`ObjectNewReserve` supplies both continuations using concrete
`PyObject_Malloc` dispatch and the verified memory-error reserve.
A successful allocation returns the original pool and updated type
count. Failure consumes the appropriate reserve entry and leaves the
type count alone. The selected allocator callback must satisfy the
object-domain allocation contract, including base alignment.
