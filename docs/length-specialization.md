# When a call to len can be specialized

Consider a program whose argument installs a replacement for `len`.

```python
def run(switch):
    return len(switch())
```

[The checked example](../theories/Palladium/ExpressionRebinding.v)
uses a code table containing the string `"len"`. It compiles the
expression to five instructions and a return step.

| Instruction | Effect |
| --- | --- |
| `LoadNameLiteral 0` | Load the rooted string identity from the name table |
| `ResolveGlobal` | Look up the current callable and save it on the stack |
| `ReadLocal 0` | Load the object bound to `switch` |
| `InvokeObject 0` | Run it and push its result, possibly changing the namespaces |
| `InvokeObject 1` | Call the saved object with the result |

[Global lookup](../theories/Runtime/GlobalLookup.v) tries globals
before builtins. A genuine miss permits the second search. An exception
from the first search propagates, even if it happens to be a
`KeyError`. [The Iris rule](../theories/Iris/GlobalLookup.v) returns
the name loan and transfers one owned reference for a hit.

## Specializing a captured callable

[ExpressionLength.v](../theories/Palladium/ExpressionLength.v)
defines `builtin_length` by the behavior of an object. It must implement
[scalar size followed by integer construction](../theories/Runtime/Boxing.v).
The size method can mutate the heap, call back or raise. A successful
measurement produces a bounded scalar. Boxing runs in the resulting
world and can return a cached integer or raise a second kind of error.

`length_after_lookup` retains the lookup and its effects. To remove it,
`stable_length` requires that this lookup always returns the known
callable and leaves the world unchanged. The optimized code evaluates
the argument, then uses `MeasureLength` and `MakeInteger`. A scalar
caller can use `MeasureLength` alone.

`specialize_length_results` preserves all possible result and final
state pairs, including the pending exception. `specialize_length_safe`
also preserves safety. For that stronger statement, every successful
measurement must enable a boxing step. An exceptional step suffices.
[The sequencing proof](../theories/Palladium/ExpressionSequence.v)
keeps this progress requirement explicit.

## Checked outcomes

The example uses an argument that installs an identity function as the
new global `len`. It proves safety and constructs a terminating execution
for each case.

| Starting condition | Observation |
| --- | --- |
| Only the original builtin is visible | Return the integer object for 7 |
| Call again with the global shadowing the builtin | Return the original receiver by identity |
| Only a replacement builtin is visible | Return the original receiver by identity |
| Both namespaces lack the name | Raise before evaluating the argument |
| Argument, length method or integer construction fails | Preserve the rebinding and propagate the corresponding exception |

[The native test](../examples/length/check_length.py) runs the first
four cases against a C extension with a length slot. The allocation
failure is a modeled case. [CPython's builtin proof](cpython.md#from-scalar-length-to-the-builtin-result)
starts at entry to the identified function. It does not assume that
every call written with the spelling `len` reaches that function.
