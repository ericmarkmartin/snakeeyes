# CPython C recursion guards

[RecursionAPI](../implementations/cpython/RecursionAPI.v) proves
`Py_EnterRecursiveCall` and `Py_LeaveRecursiveCall` against the
[C binding](../theories/CAPI/Recursion.v) of the shared
[Iris contracts](../theories/Iris/Recursion.v). It links both public
bodies to their inline helpers, including the previously verified
thread-local `_PyThreadState_GET`.

[RecursionClients](../implementations/cpython/RecursionClients.v)
connects the two wrappers and the generated [guard client](../examples/recursion/recursion.c)
to the implementation. The client leaves exactly once on success and
never on failure.

## Counter and exit cases

[RecursionBudget](../implementations/cpython/RecursionBudget.v)
uses the actual 32-bit fields `c_recursion_remaining` and
`recursion_headroom` at byte offsets 52 and 56 of a 312-byte
`PyThreadState`. The proof checks the old counter before deciding
whether the slow helper is needed.

| Count before entry | Count after entry | Public result | Leave obligation |
| --- | --- | --- | --- |
| Positive `n` | `n - 1` | 0 | Yes |
| 0 | −1 | 0 | Yes |
| −1 | −1 | 1 | No |

[RecursionOverflow](../implementations/cpython/RecursionOverflow.v)
tracks the failing call through its temporary count of −2. The helper
raises headroom to 1, reads `PyExc_RecursionError`, passes the exact
`maximum recursion depth exceeded%s` format and caller's string to the
formatter, then restores both fields and returns −1.
[RecursionEnter](../implementations/cpython/RecursionEnter.v) proves
that the short-circuit C expression converts that −1 into 1. The
formatter contract preserves the borrowed string and both counter
fields and installs an exception satisfying the
[overflow relation](../theories/Runtime/Recursion.v). It can account for
an error while formatting the diagnostic.

[RecursionState](../implementations/cpython/RecursionState.v) combines
exclusive counter ownership with the existing ghost map of outstanding
guards. A successful entry inserts a permission at the new depth. Leave
requires that exact permission, increments the field and preserves any
pending exception. The proof bounds the counter between −1 and
`INT_MAX` on API boundaries and checks both arithmetic operations. The
interpreter data and exception indicator are parameters of this model.
It covers ordinary entry on the GIL build with zero initial headroom
and no `USE_STACKCHECK`. Fatal overflow recovery is outside the proof.

## Internal calls

[RecursionBridge](../implementations/cpython/RecursionBridge.v) supplies
the same entry and leave code to internal callers with a known budget.
An internal caller can hold the read share of its diagnostic string as
the token for leave. The nested runtime owns the decremented counter.
[BuiltinBudget](../implementations/cpython/BuiltinBudget.v) applies
this to a [built-in C echo function](cpython-vectorcall.md). For a
nonnegative budget, `link_budget_echo` supplies either call route
without any formatter assumption. The general dispatcher lemma also
supports a negative budget under an explicit diagnostic contract.

## Extraction

The `recursion` mode of
[generate-cpython-runtime](../scripts/generate-cpython-runtime)
extracts the functions from pinned `Python/ceval.c` and its included
headers. It checks the projected layout and signatures and records
the original functions in `RecursionCode.v`.

* RefinedC rejects the nested postfix decrement. The generator checks
  the exact expression, saves the old value in a local and explicitly
  subtracts one from it for the store. It compares native object bytes
  with the original, retaining the inline function during this check.
* The one `_PyErr_Format` call uses a fixed-arity adapter with a
  `const char *` suffix. The generator checks the original call and
  compares native object bytes after inlining the adapter.
* RefinedC lacks the C predefined identifier `__func__`. On the
  unreachable fatal branch the generator checks its sole occurrence
  in `_Py_CheckRecursiveCall` and gives the corresponding string a
  named address.

The theorems verify the translated forms. The native comparisons are
regression checks for this build. The variadic call semantics, formatter
implementation and original source equivalence remain open.
