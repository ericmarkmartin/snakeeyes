# Length hints during sequence conversion

CPython 3.13.15 calls `PyObject_LengthHint` in the generic iterable paths of
`PySequence_List` and `PySequence_Tuple`. The relevant code is in
`Objects/listobject.c` (`list_extend_iter_lock_held`) and `Objects/abstract.c`
(`PyObject_LengthHint`, `PySequence_Tuple`). The declaration in
`Include/cpython/abstract.h` is outside the Limited API. The native regression
therefore enters through the two existing Stable ABI clients.

Both paths acquire the iterator before estimating the original source.
The default is eight for a list and ten for a tuple. A successful estimate
can be zero while the iterator still has elements. Fast paths for exact
builtins are covered separately in [sequence conversion](sequence-conversion.md).

## Callback boundaries

`Runtime/LengthHint.v` separates ordinary length, special lookup, invocation,
and validation. `probe` connects a length-slot presence test with an ordinary
length operation. A missing slot needs no exception.

| Step | Outcome |
| --- | --- |
| Ordinary length succeeds | Use that result without consulting the hint descriptor. |
| Ordinary length raises `TypeError` | Clear it and look up the descriptor in the resulting world. |
| Descriptor is absent | Use the default. |
| Descriptor raises | Propagate the exception, including `TypeError`. |
| Bound callable raises | Release its reference with the exception pending. Clear `TypeError` and use the default, or propagate any other exception. |
| Result is `NotImplemented` | Release it and use the default. |
| Result fails `PyLong_Check` | Report `TypeError`, then release it. There is no conversion via `__index__`. |
| Integer exceeds the signed range | Report overflow, then release the result. This includes values below `PY_SSIZE_T_MIN`. |
| Integer is negative and representable | Release the result with a clear indicator, then report `ValueError`. |

`Runtime/HintTrace.v` gives local reduction rules. These permit arbitrary
behavior outside the worlds visited by a particular call. The result check
runs in the world left by releasing the bound method. A release consumes
one owned reference and need not cause the object to be destroyed.

## Ownership and examples

`Iris/LengthHint.v` and `Iris/HintResult.v` compose the callback, exception
and release bindings. The caller retains the source on both exits. Special
lookup and the call each produce a separate owned temporary on success,
even when all three identities coincide. `Iris/RealizeHint.v` proves
realizability given realizable primitives.

`Runtime/EffectProgram.v` and `Iris/ProgramCall.v` provide reusable
deterministic implementations of relational effects over an object pool.
The two `HintProgram.v` modules connect the executable estimator to the
relation and the Iris contract. The two `HintExample.v` modules allocate
a closed pool and exercise reentrant clearing, exception boundaries,
signed narrowing and aliased temporaries. The small model uses a signed
maximum of 127 to make boundary examples easy to read. Its callbacks
supply descriptor behavior, integer classification and exception identity.
It does not verify the CPython C bodies or the Python methods themselves.

`examples/collections/check_collections.py` checks both clients against the
native signed range, including a descriptor installed by a failing
`__len__`, an iterator with its own forbidden hint, temporary finalization
order, noninteger return values and a self-returning callable.
