# Constructing and binding descriptors

The [C clients](../examples/descriptors/Proof.v) use the four
`PyDescr_New*` constructors and `PyWrapper_New`. They take a live
type and a [static definition](../theories/CAPI/DescriptorDefs.v),
or a wrapper descriptor and a compatible instance. The [Iris contracts](../theories/Iris/Descriptors.v)
preserve the inputs and return a new reference on success. The wrapper
precondition matters because CPython uses assertions for these checks.
For example, `int.__add__` and an integer meet it.

## Retention

The [construction rules](../theories/Runtime/Descriptors.v) separate
allocation from name interning. If interning fails, the incomplete
descriptor is released with the original exception pending. On success
the descriptor stores the owner, the interned name and the definition.
The C records stay readable even after the constructor returns. Get-set
entries carry the callback protocol, including responsibility for any
storage reached through the closure.

The [storage proof](../theories/Iris/DescriptorStorage.v) transfers
the temporary name reference into the descriptor's edges and preserves
the borrowed class. The proof starts after reservation and decoding,
when the private object's ID is still fresh. A wrapper stores strong
edges to the slot descriptor and the bound receiver. It uses the same
allocation rule as built-in functions. All three cases let a client
promote a retained edge to an independent root.

## Attribute access

* Instance methods check calling conventions before allocation. Class
  methods defer the check until binding. A class method uses the supplied
  type, or the receiver's actual type when none was supplied. Binding on
  a subclass preserves the original defining class for `METH_METHOD`.
* [Attribute lookup](../theories/Runtime/Attributes.v) gives a member
  or get-set descriptor precedence over an instance field. A get-set
  carries both descriptor slots even if one of the callbacks is null.
  A missing callback raises an attribute error. An instance field can
  shadow a method.
* A member marked `Py_AUDIT_READ` runs the audit hook before reading.
  The load uses the world left by the hook, which may have run Python
  code. Deletion passes an absent value to the appropriate writer.

The [native checks](../examples/descriptors/check_descriptors.py)
use a heap type, a Python subclass and real callbacks to test these
distinctions. The [adapter](../examples/descriptors/inspect.c) checks
both record layouts. The constructor proofs rely on the API contracts.
Binding, field access and callbacks are runtime operations, with the
concrete implementations of the callbacks left to their providers.
