# From raw storage to an instance

The [runtime rules](../theories/Runtime/ObjectInit.v) distinguish a
compatible block owned by the caller, an instance with an initialized
header, and an instance ready for general Python use. A binding supplies
the class layout, freshness criterion, header interpretation and the
permissions needed to finish initializing the payload.

## Initializing a block

`PyObject_Init` and `PyObject_InitVar` consume an exclusive object-domain
block. On a non-null input, the result is the same address with an initial
strong reference, a class edge and the previous bytes beyond the header.
The variable header also records the supplied item count. A null input
takes the `PyErr_NoMemory` path. The indicator must be clear on entry.
This profile assumes the pinned, initialized release runtime and its
normal allocation and tracing hooks.

The contract requires an appropriate ready class. In particular,
`raw_ok` excludes GC metadata, special headers such as integers, inline
storage and incompatible deallocation. A fixed header needs a fixed-size
class. A variable header here requires a nonnegative count and a positive
item size. The block must belong to the class's allocator and meet its
alignment requirements. An object-domain ticket carries those allocator
guarantees. The caller must finish any required field initialization
before publishing the instance. The `fresh` resource holds that obligation
together with the strong reference.

[install_instance](../theories/Iris/ObjectInit.v) inserts a plain
instance in the shared object graph. It needs an existing class and a
previously unused logical identity. The proof issues one client root and
a full object fact. It leaves byte permissions to the binding.

## Generic allocation

For `PyType_GenericAlloc`, the pinned allocator rounds up
`tp_basicsize + tp_itemsize * (nitems + 1)` to pointer alignment. The
extra item contributes to capacity but not logical length. Preheader
and inline storage count towards allocation size separately. The rule
excludes signed overflow in the addition and bounds the complete
mathematical allocation by the signed size limit. The ordinary body
beyond its header is initially zeroed. The layout hypothesis covers a
valid generic allocator and the runtime's own GC and inline-value setup.

`PyType_GenericNew` invokes the selected `tp_alloc` with zero items. It
ignores the positional and keyword arguments. With the generic allocator
installed, `wp_default_new` recovers the zeroed payload rule. A custom
slot supplies its own allocation effect and ownership on success. Its
callback can change the world or raise a different exception.

## C translation and checks

The [client](../examples/object_init/object_init.c) passes the result of
`PyObject_Malloc(sizeof(PyObject))` straight to `PyObject_Init`.
[wp_allocate_fixed](../examples/object_init/Proof.v) composes both
contracts for a plain class with no payload. It covers either pointer
encoding of null in Caesium. The [native tests](../examples/object_init/check_object_init.py)
exercise fixed and variable instances, prefilled bytes, reference counts,
null inputs and a custom allocator.

The pinned frontend flattens the two views of CPython's anonymous
reference-count union into consecutive fields. That would give the
wrong offset for `ob_type`. [The translator](../scripts/generate-length)
projects the Limited API header to the public `ob_refcnt` view. It
checks the original and projected layouts with the native compiler.
`header_layout` independently checks the generated sizes and offsets in
Rocq. This profile uses 16-byte fixed and 24-byte variable headers.
The CPython [implementation proofs](cpython.md) use separately checked
internal layouts, including the split count when required.
