# Boxed and unboxed float conversion

`Runtime.FloatMethods` and `Runtime.NumberFloat` refine the control
flow of `PyNumber_Float` in CPython 3.13.15 `Objects/abstract.c` and
`PyFloat_AsDouble` in `Objects/floatobject.c`. They use the existing
opaque double type. The effect results distinguish a returned double
from an exception even when both use the C encoding of `-1.0`.

## Choosing the operation

| Receiver | `PyNumber_Float` | `PyFloat_AsDouble` |
| --- | --- | --- |
| Exact float | Transfer another root for the receiver | Read the payload |
| Float subclass | Follow effective numeric slots, or copy the payload if both slots are absent | Read the stored payload directly |
| Other object with `nb_float` | Validate the slot result | Validate it and return its payload |
| No `nb_float`, with `nb_index` | Convert the index and box it | Convert the index |
| Remaining inputs | Try [the sized parser](float-input.md) | Install a type error |

Slot precedence is decided in the initial world. The slot can mutate
the receiver's class before it returns. The diagnostic for a wrong
return type receives both the original receiver and the returned
object in the new world.

## Roots and callbacks

An exact slot result is already an owned float. Boxed conversion
transfers that reference to the caller. Unboxed conversion reads the
payload and releases the object. Both APIs issue a deprecation warning
for a strict subclass. They read the payload **after** that warning,
release the result, then box only if requested. If warning or result
validation fails, release runs with the error pending. The worker
proofs require a payload for every exact float and a successful
warning to leave a float payload available.

Both APIs use the internal index service, which can produce an integer
subclass. The temporary is held across `PyLong_AsDouble`. Integer
conversion overflow is pending when it is released. The theorem
`indexed_value` connects the opaque conversion argument to the acquired
mathematical integer under the shared-payload hypothesis
`matching_index`. The more general relation can use the public
`PyLong_AsDouble` effect directly.

`ResultCheck` in Runtime and Iris supplies the shared exact-type check,
subclass warning, post-warning read and cleanup rules for a scalar or
a structured payload. `Iris.ResultLoan` threads a method result and receiver loan through
a validator. Independent ownership permits an aliased return. A
successful result can be transferred directly or released before a
new allocation. `Iris.ScalarLoan` connects existing scalar contracts
to operations that pass a loan through their unboxed result.
`Iris.FloatMethods` and `Iris.NumberFloat` derive implementations and
realization lemmas from the component services. They retain the
exception indicator and all post-callback world changes.

`CAPI.NumberFloat` specializes each portable contract to Caesium.
It also supplies compatibility rules with the existing public
conversion and extraction contracts. The boxed projection requires
an exact result on the parser and boxing routes, faithful exact-type
observations and coverage of the more detailed effects. The unboxed
projection requires coverage of the non-payload path by
`Floating.convert_float`. Independent use of the more detailed
contracts does not require either projection.

## Verification and native checks

* `examples/conversion/NumberFloat.v` proves the generated boxed
  wrapper's exact-object identity, override transfer, cleanup before
  reboxing, warning failure, index overflow and known-spelling rules.
* `examples/floating/Dispatch.v` verifies the unboxed wrapper, its
  receiver-subclass bypass and the exception probe after a temporary
  index represents a successful `-1`.
* The native checks exercise both wrappers with a replacement slot
  installed by a warning, warning-as-error, post-callback type names,
  strict-subclass destructors, large index overflow and text fallback.
  The tests restore their warning state on exit.

## A warning handler that calls back into conversion

`Runtime.FloatSceneGraph` gives the receiver a misleading instance
attribute named `__float__`. Its class inherits both `__float__` and
`__index__`. Implicit method lookup selects the inherited float method
first. It returns a strict subclass with payload `MinusOne`. A warning
handler changes the class dictionary while that result is rooted.

The successful boxed trace in `Runtime.FloatReentry.repeated_call`
has six events.

1. Call the inherited method on the receiver.
2. Emit the warning and install the replacement method.
3. Reenter conversion on the same receiver and invoke the replacement.
4. Drop the nested result, an exact float with payload `Seven`.
5. Read and release the original subclass result.
6. Box its `MinusOne` payload.

A later call on the receiver returns the exact replacement result.
The first call to `PyFloat_AsDouble` takes the same path through step 5.
Calling it directly on the subclass bypasses that subclass's override.
The proof of `nested_actual` justifies using a simpler warning service
for the nested call. Lookup in the updated graph selects a method that
either returns an exact float or raises, so no second subclass warning
is possible.

`source_result` also covers a warning handler that raises immediately,
a replacement that raises on reentry, a wrong result from the original
method, and an original method that raises. The release event records
any exception pending at the point of cleanup. All five unboxed cases
encode `-1.0`. The generated exception probe distinguishes them without
a floating-point comparison.

### What is implemented

* `Iris.FloatProtocol` derives both public bindings from a common set of
  services. `DirectMethod` in Runtime and Iris covers function descriptors
  with an inert target release. The function body may change the world.
  The general method model remains available for effectful descriptors.
* `Iris.FloatIndex` implements method selection, integer observation and
  temporary acquisition. `Iris.GraphScalar` updates the exception root
  on a scalar reply. `Iris.ReenterLoan` keeps the original receiver and
  the provisional result live across a nested object-producing operation.
* `Iris.FloatReentry` constructs both bindings. `Iris.FloatExecution`
  starts with a checked closed heap and fresh ghost names, runs every
  source case and proves that repeated reads preserve independent roots
  even for a repeated exact identity. It also exercises `__index__`
  returning either `-1` or `2**4096` and release under pending overflow.
* `examples/conversion/FloatGraph.v` and `examples/floating/FloatGraph.v`
  specialize the generated C wrapper proofs to these effects, conditional
  on the corresponding Caesium API contracts. The native tests additionally
  check the order of callbacks, the exact result's reference count and
  the propagated exception under CPython.

The finite model reserves the object identities used in the example.
A boxed result always carries an independent root. Reusing a reserved
identity makes no claim of freshness for a particular allocation.
The model has no textual or buffer inputs and fixes the two integer
conversions to opaque outcomes. These executions exercise the logical
services without a C allocator, a floating-point implementation or an
interoperability proof.
