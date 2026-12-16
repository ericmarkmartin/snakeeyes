# Linking a condition to CPython and Palladium

[ConditionTrace](../examples/length/ConditionTrace.v) relates the
language-independent [condition rules](graph-conditions.md) to
[Palladium](palladium.md). The initial world, result, exception and
final world agree in both directions. The relation allows a callback
to have several outcomes or no completed execution.

| Client | Palladium transitions on success | When a callback raises |
| --- | --- | --- |
| Guarded length | 2 for either Boolean | 1 during truth, 2 during size |
| Return one operand | 3 | 1 during truth |

These numbers count transitions of the Palladium program. A callback
can do arbitrary work within a transition. The operand rule assumes
the two locals already exist. In the frame the right local is at index
zero and the left one at index one.

[GraphDispatch](../examples/length/GraphDispatch.v) links the generated
C clients to the CPython bodies of `PyObject_IsTrue`, `PyObject_Size`
and `Py_NewRef`. It reuses the same [resolved size handlers](resolved-truth.md)
for both method lookups and the existing proof of the reference
increment. The operand proof accepts either separate argument loans
or one loan shared by both positions. For each completed C execution
the postcondition includes a matching Palladium run and the updated
runtime resources.

The link requires the physical table and size-handler resources, the
Boolean callback contract and, on the operand path, permission to
increment the selected receiver's count. It leaves object layout and
the reference-count representation in the CPython binding. The proof
does not require a CPython implementation of Palladium.
