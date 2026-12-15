# Reasoning about Python callbacks from C

Consider a C client that receives a Python object and calls
`PyObject_Size`. The callback can run Python, invoke C again, change
the object's class, or raise. The client still holds its reference on
return. A proof that needs the same method or payload for a second
call must establish that fact in the world left by the first call.

## Working through a length call

1. [The generated C client proof](../examples/length/Proof.v) applies
   [the Caesium contract](../theories/CAPI/Size.v). For an unknown
   object it obtains a bounded length with a clear exception indicator,
   or −1 with an exception pending.
2. [The generic Iris contract](../theories/Iris/Size.v) states the same
   logical obligations. The equivalence proof in the C binding supplies
   the return encoding and the concrete weakest precondition.
3. [Method lookup and binding](methods.md) use the receiver's class,
   retain the bound target and any leading argument, invoke it, and
   release the temporaries. The invocation can be implemented in any
   language with a suitable binding.
4. [Length conversion](index-length.md) can invoke a second Python method,
   `__index__`. Validation, warnings, overflow and cleanup all contribute
   to the final state. A proof for a known method can establish a specific
   result by refining this relation.
5. [The CPython proof](cpython.md) follows the extracted C slot dispatch.
   It assumes a specification for the selected callback. Connecting a
   particular Python function body to that specification requires a
   semantics for its execution.

The [tuple implementation](tuple-implementation.md) gives a different
way to discharge the logical obligations for a known object. It proves
reads and ownership transfers from an authoritative graph, including
the case where several positions refer to the same object.

## Where reentrancy matters

| Operation | What to check |
| --- | --- |
| [Truth](method-truth.md) | A missing `__bool__` permits a length fallback. A raised or invalid result does not. |
| [Unary arithmetic](unary-number.md) and [hashing](method-hash.md) | A result can alias the receiver. A missing hash slot can require type initialization and a second lookup. |
| [Binary operations](operators.md) and [reflected methods](method-arithmetic.md) | Comparing descriptors can itself replace the reflected method before invocation. |
| [Rich comparison](comparison.md) and [Python comparison methods](method-comparison.md) | A reflected result, an identity shortcut and a declined operation have different consequences. |
| [Attribute reads](attribute-hooks.md) and [writes](attribute-writes.md) | A captured hook can survive replacement. Releasing a successful setter result can run more code. |
| [Subscriptions](method-items.md) and [optional lookups](filtered-lookup.md) | The selected route determines which exceptions count as absence. [Exact dictionaries](lookup.md) distinguish a miss from a hash callback raising `KeyError`. |
| [Table probes](hash-probes.md) and [dictionary updates](dict-update.md) | After equality and cleanup, validate the saved table and key before using an entry. |
| [Iterator construction](method-iteration.md) and [membership](sequence-search.md) | Releasing an invalid iterator or a temporary item can run a finalizer. |
| [Sequence products](sequence-products.md) and [collection clients](collections.md) | Clearing a list can trigger callbacks that repopulate it. |
| [Named calls](named-calls.md), [type calls](type-call.md) and [type tests](type-checks.md) | Method binding changes argument placement. Construction can change the initializer or return an unrelated object. |
| [Rendering](method-render.md) | Conversion validates a method's result and accounts for release on errors. |
| [Weak references](weak-capture.md) and [cyclic finalization](cyclic-weakrefs.md) | Acquiring a strong reference establishes liveness. Resurrection leaves a cleared weak reference dead. |
