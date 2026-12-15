# Hash slots and Python integer results

`Runtime/MethodHash.v` specializes the existing `PyObject_Hash` contract.
Its lookup distinguishes the generic Python slot, the built-in integer
slot, the disabled handler and a caller-supplied native slot. A missing
slot can trigger type initialization. `Runtime/PreparedSlot.v` and
`Iris/PreparedSlot.v` capture that pattern for arbitrary slot calls.
An already installed slot takes precedence over initialization. If
initialization succeeds, the second lookup reads the updated world.

## Python method path

The generic slot looks up `__hash__` on the class. A descriptor can
return a bound method, return Python `None`, or raise. In the latter
case CPython 3.13.15 reports an unhashable type with the lookup
exception still pending. The `unhashable` relation receives this
indicator and models replacement of the error. A method body exception
propagates after the method target is released. If a descriptor
returns `None`, the target is released without being called.

A returned integer subclass is accepted. An object that merely has
`__index__` is rejected. For a wrong type CPython releases the result
before installing the type error. For an integer it runs the signed
conversion and releases the result after obtaining the final hash.

`Runtime/HashInteger.v` reuses `as_ssize` to distinguish two cases.

* A value that fits in `Py_ssize_t` is preserved, except that `-1`
  becomes `-2`. This conversion handles the valid signed minimum.
* An oversized result causes an internal conversion error. The slot
  clears it, then hashes the surviving integer via the built-in integer
  handler. That handler reduces the magnitude modulo the hash modulus,
  reapplies the sign and reserves `-1`. It bypasses any subclass
  override of `__hash__`.

For example, on the 64-bit target a Python method returning
`2**61 - 1` produces that exact hash. Hashing the integer itself
produces zero. `wp_modulus` proves both results about the same generated
C wrapper. `wp_fitting_hash` and `wp_oversized_hash` are quantified over
the full integer ranges.

## Proof boundaries

`Iris/HashInteger.v` takes a signed conversion binding with the generic
`as_ssize_spec`. It uses the logical success or failure tag, so a
successful signed `-1` cannot be confused with an exception. It can
reuse the integer observer of the index protocol. It requires
preservation of the rooted integer's value across a conversion error
and its cleanup. `Iris/MethodHash.v` combines a method probe,
target release, result conversion and a caller-handle loan into
`generic_hash_spec`. Native slot behavior, pending error replacement,
and type readiness remain primitive implementation obligations.

`Runtime/HashOverride.v` provides a finite witness for descriptor
dispatch, conversion and readiness. `examples/number/Hashes.v` applies
the trace proofs to the existing generated client. The Python tests in
`examples/number/check_number.py` cover integer boundaries, a failing
descriptor that replaces the class method, a descriptor returning
`None`, finalizer order and oversized integer subclasses with hostile
overrides. They run in the standard native check. The unready-type
cases are logical examples and do not construct an unready C type in
the native tests.

The pinned source paths are `Objects/object.c` in `PyObject_Hash` and
`PyObject_HashNotImplemented`, `Objects/typeobject.c` in `slot_tp_hash`
and `lookup_maybe_method`, `Objects/longobject.c` in `PyLong_AsSsize_t`
and `long_hash`, and `Include/cpython/pyhash.h` for the platform moduli.
The arithmetic proof uses the mathematical residue formula. The
[CPython integer proof](cpython-hash.md#integer-hashing) derives that
formula from the digit loop, including signed inputs and sentinel
replacement.
