# Iterator slots and cleanup

The [dispatcher](../theories/Runtime/IteratorDispatch.v) refines the existing iterator relations. The [Iris implementation rules](../theories/Iris/IteratorDispatch.v) derive the original get-iterator contract from slot lookup, slot execution, cursor creation, validation, error formatting and release. The [next rules](../theories/Iris/IteratorNext.v) derive the original next contract, including the distinction between exhaustion and a pending error.

## Constructing an iterator

[PyObject_GetIter and PyObject_GetAIter](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L2847-L2907) look up the effective slot, run it and check the returned object in the world left by the call. A synchronous source without an iterator slot may use the [sequence cursor](iterators.md). Async iteration has no sequence fallback. If a slot returns an invalid object, the runtime sets an error before releasing the temporary. Release may reenter the runtime with the error saved and restore it in a changed world.

The [Python slot model](../theories/Runtime/MethodIteration.v) separates special-method lookup and descriptor binding from calling the resulting target. In the [3.13.15 synchronous slot](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9747-L9785) these distinctions matter.

| Outcome for `__iter__` | Next action |
| --- | --- |
| Lookup misses | Probe `__getitem__` |
| Descriptor getter raises | Clear the exception and probe `__getitem__` in the resulting world |
| Resolved target is `None` | Drop the target and report a type error |
| Method body raises | Release the target and propagate the exception |
| Method returns | Release the target and validate the result |

Probing `__getitem__` obtains the method target without invoking it. The slot drops that temporary before [PySeqIter_New](https://github.com/python/cpython/blob/v3.13.15/Objects/iterobject.c#L15-L31) rechecks sequence support. This can matter even if the check succeeded earlier.

The [async slots](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L10163-L10198) replace a failing getter with a missing-method error. The synchronous `__next__` slot propagates getter failures. [PyIter_Next](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L2916-L2931) subsequently consumes a matching stop exception, including a subclass, and preserves any other error. A Python `None` item still carries its own reference.

## An invalid result with a finalizer

In [the example](../theories/Runtime/IteratorCleanup.v), the first `__iter__` call returns an invalid object whose cleanup installs a new method on the source class. The caller handles the type error before retrying. The new method returns the source itself and the next step raises a stop exception.

The [graph proof](../theories/Iris/IteratorCleanup.v) starts with externally held references to the receiver, replacement function and two exception objects. It allocates the invalid temporary, retains the pending error across finalization and proves retirement of the temporary. The retry adds an independent root for the receiver. The step drops the stop exception's extra root. The finalizer registry and retirement fact are retained.

[The generated C clients](../examples/iteration/Cleanup.v) prove the error, retry and exhaustion outcomes under API contracts specialized to this model. [Native cases](../examples/iteration/check_iteration.py) also exercise class changes during the sequence probe and descriptor failures. The model supplies example callback effects and assumes the primitive bindings satisfy their specifications. Verifying CPython's implementations of those primitives remains separate work.
