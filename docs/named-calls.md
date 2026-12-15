# Named calls and receiver forwarding

Two lookups can return the same function with different calling
conventions. Suppose `Box.run` is a function and `box.run` also stores that
function as an instance attribute. An optimized call on an ordinary
instance can invoke `Box.run(box, value)`. With the instance attribute
present, the same operation invokes `Box.run(value)`.

[Runtime/MethodLookup.v](../theories/Runtime/MethodLookup.v) follows
[CPython's method lookup](https://github.com/python/cpython/blob/v3.13.15/Objects/object.c#L1538-L1624).
The lookup result carries a callable identity and a flag saying whether
it still expects the receiver.

- An override of normal attribute access or a non-exact name can select
  ordinary attribute lookup. Its result is ready for use.
- On the projected path, a method descriptor takes an implicit receiver
  when there is no instance field. An instance field wins even when it
  has the same identity as the class field.
- Other projected lookups use the existing generic attribute rules,
  including data descriptors, getters and errors. If class readiness or
  a dictionary probe can reenter, a separate effect describes that work.

[Runtime/VectorDispatch.v](../theories/Runtime/VectorDispatch.v) applies
the same [type and call-slot selection](type-call.md) to positional
and keyword vectors. Selection runs after the lookup. A getter may
have changed the class in the meantime.

## Ownership across a lookup

The [lookup proof](../theories/Iris/MethodLookup.v) obtains one
reference to the callable. The receiver already has a loan in the
vector. [Forwarding](../theories/Iris/VectorForward.v) either passes
that loan to the direct call or saves it outside the call. Both paths
restore the original frame. Releasing the callable can run cleanup
and must preserve any pending exception.

[GraphRead](../theories/Iris/GraphRead.v) allows a pure projection
of the current authoritative object graph. It returns the authority
to the continuation. A later read may observe different attributes.
The [reentry proof](../theories/Runtime/VectorForward.v) needs the
argument objects to remain live. Root loans provide that fact. For
keyword calls it additionally checks that the names tuple still has
the same elements and that the same strings identify the keys.
Positional calls need no such assumption.

## Binding to a flat array

The [assembly theorem](../theories/CAPI/VectorAssembly.v) combines the
following steps.

1. Use the count contract to remove the offset bit. Obtain the
   optional names tuple and read its elements from the graph.
2. [Load the array](../theories/CAPI/VectorRead.v) using a finite
   sequence of Caesium pointer loads. The number of loads is the
   positional count plus the number of names. Neither an empty array
   nor a scratch prefix requires an extra load.
3. [Resolve each occurrence](../theories/CAPI/VectorLoan.v) through
   a handle loan. Aliased values contribute separate obligations.
   Hold the array storage and prefix rights for the caller.
4. [Acquire temporary key roots](../theories/Iris/VectorKeys.v), invoke
   the selected operation and release those roots on either exit.
   [Publish](../theories/Iris/VectorExport.v) the result separately
   from the input loans.

This implementation strategy copies logical identities before
dispatch. A runtime forwarding the physical array directly can use
the existing [cell rules](../theories/CAPI/VectorArray.v). When the
receiver is passed on, the offset flag must be cleared. Skipping it
can expose its slot as scratch when the caller granted permission.
These are the two branches of
[`PyObject_VectorcallMethod`](https://github.com/python/cpython/blob/v3.13.15/Objects/call.c#L830-L868).
The assembly theorem assumes the count, handle and publication
components and a direct-call contract. A proof for particular runtime
code would also need to relate that code to the composition.

## Checks

[VectorCases](../theories/Runtime/VectorCases.v) includes a data
descriptor that replaces itself with a function, then returns that
same function. Two consecutive calls invoke it first without and then
with the receiver. The [Iris proof](../theories/Iris/VectorCases.v)
retires the old descriptor during lookup, preserves the arguments
and returns an independent root for a keyword value also present
among the positional arguments.

[Projection.v](../examples/vectorcall/Projection.v) proves results
for the generated C clients with the existing API contracts.
[Native tests](../examples/vectorcall/check_vectorcall.py) check the
two offset modes, descriptor precedence, instance shadowing, failures
during lookup and invocation, and restoration of the argument cells.
