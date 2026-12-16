# Real and imaginary component access

The two Stable ABI operations `PyComplex_RealAsDouble` and
`PyComplex_ImagAsDouble` can each run Python code. Their shared control
flow in CPython 3.13.15 is in `Objects/complexobject.c`, lines 262–337.
The Rocq model keeps both doubles opaque.

## Dispatch and ownership

| Situation | Effect |
| --- | --- |
| The receiver has a native complex payload | Read the requested field directly, even on a subclass. |
| Its type has a `__complex__` descriptor | Bind the descriptor and call the resulting object with no positional arguments. |
| Lookup finds no method | Convert through `PyFloat_AsDouble`. On success, return its value for the real part or positive zero for the imaginary part. |
| A getter or method raises | Propagate the exception, including an `AttributeError` from a getter. |

`Runtime.CheckedMethod` binds a descriptor even when the method model
offers a direct function plan. Its `selected_equiv` lemma connects this
path to the shared special-method semantics. The receiver stays rooted.
The captured callable has its own temporary root and is released on both
exits from its body. On success, validation uses the world **after**
that release.

`Runtime.ComplexMethods` uses the same `ResultCheck` rules as
[float conversion](number-float.md). An exact complex result supplies
the pair immediately. A strict subclass first issues a deprecation
warning. After a successful warning, validation reads the payload
available in the resulting world. An unrelated type triggers a type
error. Result release preserves any pending error. The component
projection carries the final world unchanged, including effects from
releasing the result.

Every call repeats these steps. A real call followed by an imaginary
call on the same receiver can observe two different methods. The first
call may have changed the class dictionary. A successful real result
can equal the `-1.0` error sentinel. The model uses the separate error
indicator to distinguish those outcomes.

## Proof boundaries

* `Runtime.ComplexTrace` gives precise reduction rules for descriptor
  failure, call failure, exact returns, invalid results, and warning
  success or failure. `Runtime.ComplexAccess.access_equiv` proves
  equivalence to the earlier `Floating.extract` relation when its
  `try_complex` parameter is instantiated by the detailed probe.
* `Iris.CheckedMethod` combines explicit getter, call, release, validation
  and fallback contracts. `Iris.ComplexMethods` derives the component
  operations and proves their realization from realizable services.
* `CAPI.ComplexMethods.access_spec_equiv` specializes that equivalence to
  C. `examples/floating/ComplexMethods.v` applies the generated client
  proofs, including the two-call composition and mandatory float
  validation for an imaginary part with no complex method.
* The native tests use an inherited descriptor, an instance decoy and
  a callable whose finalizer installs a replacement method. The tests
  observe the replacement from the warning machinery and the second
  accessor, and cover failures at each stage. A reference release in
  the model does not by itself imply immediate destruction.


## A graph that changes between calls

`Runtime.ComplexGraph` models a receiver with a misleading instance
attribute and an inherited class descriptor. The bound callable
initially returns a strict subclass with components `(-1, 2)`. Releasing
the callable installs a replacement returning `(4, 7)`. The warning
handler reads the new method. The separate real and imaginary wrappers
therefore read `-1` and `7` even though neither method returns that pair.
`examples/floating/ComplexGraph.v` proves this result for the generated
bodies. A second case starts with no complex method. Its float callback
installs the replacement, even on the exceptional path.

`Runtime.ComplexCases` specifies seven initial states. The state records
the ordered effects and which method the class dictionary contains.
`Iris.ComplexGraph` and `Iris.ComplexCases` implement the services on a
closed object graph. They bootstrap the receiver root, track temporary
roots through calls and releases, and realize all seven executions.
This example makes a particular choice of when to run finalizers.
The graph retains the underlying identities, so releasing a root does
not physically free its storage.

## Retrying with an exception indicator

`client_imag_retry_error` discards an opaque double, tests
`PyErr_Occurred`, and only on failure clears the error and tries once
more. It returns the final borrowed exception class or null. A successful
imaginary part of `-1.0` needs no retry. The logical scalar has a tagged
result even when both exits share the same encoding.

| First attempt | Effect of clearing and retrying |
| --- | --- |
| Subclass return with successful warning | No retry. |
| Successful float conversion | No retry. The first imaginary part was positive zero. |
| Descriptor getter raises | The getter runs again. Its second error remains pending. |
| Bound callable raises | The discarded traceback releases the callable, whose finalizer installs the new method before the retry. |
| Wrong result type | The replacement installed during the first call succeeds. |
| Warning raises | Releasing the temporary preserves the warning error until clear. The replacement succeeds. |
| Float conversion raises | The class edit survives the exception. The retry calls the new complex method. |

`Iris.ScalarRetry` uses a language-independent call, test, clear and
probe. The test determines the branch. The final probe observes the
current exception class without claiming an owned reference.
`CAPI.ScalarRetry` proves the C control flow implements this rule for
an arbitrary scalar representation. `examples/floating/ComplexRetry.v`
applies it to all seven cases through the public extraction contract.

`Iris.EditIndicator` realizes probe, take, replace and clear on a graph
with editable fields. The release transition receives the installed
replacement. `Iris.ComplexRetry.save_first_error` contrasts clearing with
taking and restoring the first exception. Restoring the same exception
preserves the captured callable and the original method. The native
tests exercise retries, event order, a second getter error with a
different message, reference counts and changes during float fallback.
The Rocq implementation here is an abstract graph implementation.
The generated client theorems assume the supplied C entry contracts.
