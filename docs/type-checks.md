# Type tests and names

`Runtime/TypeChecks.v` specializes the two `test_type` operations in
`Runtime/Calls.v`. A client can keep the original opaque contract or use
`tested_calls m` to reason about a runtime that supplies the finer
`check_model`. The other call operations are unchanged. This model follows
`object_recursive_isinstance` and `object_issubclass` in CPython 3.13.15
`Objects/abstract.c`.

* An exact instance match succeeds before looking up a metaclass
  checker. A plain class target also admits the direct subtype test. A
  failed subtype test can still succeed through an optional `__class__`
  lookup, with both type comparisons made in the world after that lookup.
* A subclass test can invoke `__subclasscheck__` even when its arguments
  are identical. `PyType_IsSubtype` requires actual type arguments and
  bypasses those hooks.
* Tuple and union arguments are checked left to right under the recursion
  guard. Each failed member passes its updated world to the next member.
  A match or an exception ends the walk.
* The specialized checker path allows method lookup and descriptor
  binding, a guarded callback, dropping the checker, converting the
  returned object to truth, and dropping the answer. These stages can
  affect the next world. A failed guard still releases the checker.
  The abstract class-like `__bases__` fallback is a parameter of the
  model, as are the implementations of the individual operations. The
  proofs are conditional on the runtime satisfying these contracts.

`Iris/TypeChecks.v` and `CAPI/TypeChecks.v` share the tests, subtype,
flags and field contracts. `examples/calls/Proof.v` proves the generated
C clients, including a composition that calls `PyObject_Type`, casts the
owned result to `PyTypeObject *`, reads its name and releases the
temporary on either exit from `PyType_GetName`. Type evidence for the
cast comes from the first operation. The name is about the actual type
even when a user-defined `__class__` says otherwise.

A successful name, qualified name or fully qualified name has a text
witness in the world before releasing the temporary. The release can
have effects and preserves a pending exception. `PyType_GetModuleName`
has no text guarantee because the class dictionary can contain a
non-string `__module__` value.

The native regressions in `examples/calls/check_calls.py` exercise the
distinction between metaclass dispatch and raw subtype checks, an
apparent class differing from the actual one, and a checker that
replaces the next checker in a nested tuple.

## Implementing metaclass dispatch

[Runtime/MethodCheck.v](../theories/Runtime/MethodCheck.v) derives actual
types, class checks, tuple members and direct subtype tests from an
object graph and its effective class order. It resolves
`__instancecheck__` and `__subclasscheck__` on the target's class.
Binding the selected descriptor can raise. Its successful result
receives the tested object as its sole explicit argument.

[The Iris implementation](../theories/Iris/MethodCheck.v) derives the
same type-test contract for one dispatch layer. Its assumptions include
the runtime's route selector, lookup, descriptor and fallback operations,
callback, truth conversion, release and recursion guard. A successful
guard returns a resource that leave consumes. Both grouped checks and
checker calls use `run_at_depth`, an unindexed instance of the
[guarded call rule](../theories/Iris/Guarded.v). The same rule accepts
the existing C recursion permit indexed by remaining budget when given
a proof that the body restores that budget on both exits. Only the
tuple and union branch uses
the recursive entry's own type-test contract. It borrows the members
during traversal without freezing their class dictionaries.

[CheckOverride](../theories/Runtime/CheckOverride.v) models a check of
`isinstance(x, (First, (Second, 13)))`. Both target dictionaries contain
misleading attributes. The first metaclass checker installs a descriptor
on the second metaclass, shadowing the old inherited one. It returns a
false-valued object. The second lookup then observes the replacement.
The invalid last member is skipped on either success or failure of the
replacement checker.

The [C client proof](../examples/calls/TypeCases.v) obtains the final
status, exception and event trace from the generated wrapper for five
cases. They cover a match, a descriptor error, failed recursion entry,
a callback error and a truth-conversion error. A separate
[graph proof](../theories/Iris/CheckOverride.v) constructs the initial
roots, performs the class update while holding the first checker and
releases temporary roots in each case. The graph proof witnesses the
ownership changes of the example. The actual method bodies and world
transitions remain runtime assumptions.

The native regressions reproduce all paths except forced recursion
entry failure. They check successful release order using finalizers.
Exception tracebacks can keep objects alive after the C release, so
the error cases check callback order and exception identity.
