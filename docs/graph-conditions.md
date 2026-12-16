# Conditions and retained operands

The three [C clients](../examples/length/length.c) first call
`PyObject_IsTrue` on their first argument. They expose two different
effects of a Python condition.

* `client_guarded_length` calls `PyObject_Size` on the same argument if
  the test succeeds and returns true. It returns zero on false. Either
  service can raise, in which case the client propagates −1.
* `client_object_and` and `client_object_or` take two already available
  objects. They test the left operand once and call `Py_NewRef` on the
  selected operand. A failed test returns `NULL` without a retain.
  These clients model the choice given two objects. Evaluation of a
  source expression producing the right operand is outside this rule.

[Condition](../theories/Runtime/Condition.v) gives the relational
semantics for arbitrary effectful operations. The size lookup runs in
the world returned by the test. A false or exceptional answer can
already have changed that world. The [Iris rules](../theories/Iris/Condition.v)
compose independent truth, size and reference services. The generated
[Caesium proofs](../examples/length/Condition.v) use the same rules
and need no specification for services skipped on a known early exit.

## A single loan supports two aliases

The caller proves that it can lend either handle from a frame and
restore the frame on return. Each loan finishes before the next
starts. A pair of independent roots works, as does a single borrowed
root when both parameters are the same pointer. On success the client
returns a new strong reference to the exact selected pointer.

[GraphCondition](../theories/Iris/GraphCondition.v) implements promotion
by adding a root to a live object in the graph. The [checked examples](../theories/Iris/ConditionExample.v)
start with identities 8 and 4, each rooted once. Object 8 is a list
subclass whose only item is 5. Selecting between 8 and 4 with a false
predicate returns 4 for OR and 8 for AND. Two successes on aliased
operands leave three roots for 8, counting the original. List edges
back to 8 are accounted for separately.

## Which callback failed?

[GuardedAppend](../theories/Runtime/GuardedAppend.v) uses the
[truth and size services](graph-truth.md) on one subclass.
The sequence length method appends the receiver to itself and reports
seven. The Boolean method, when installed, appends the receiver and
reports a configured Boolean on success. Without it, truth reads the
inherited mapping count. Three installations on fresh one-item inputs
give different results.

| Test | Operations | Return | Final stored count |
| --- | --- | --- | --- |
| Inherited mapping | Read, append | 7 | 2 |
| Appending false | Append | 0 | 2 |
| Appending true | Append twice | 7 | 3 |

The [concrete client proofs](../examples/length/GraphTruth.v) use a
four-entry admission bound. With the last installation, a second
guarded call appends the fourth entry during the truth test, then
fails during size. After clearing the exception, another attempt
fails during the test itself. Both failures leave four stored entries.

The [native checks](../examples/length/check_length.py) impose this
bound in Python callbacks and check their order and exception messages.
This models a chosen refusal policy independently of CPython's allocator.
The Python class supplies both special methods, so the tested paths
use the Boolean slot and object size. The separate `AppendBox` and
`TruthBox` C fixtures exercise inherited mapping length and a false
append status. The alias regression retains two results over an
intervening size call and a failing choice. Clearing the list removes
three self-edges, and releasing both results restores the original
reference count.
