# Subscript dispatch and Python methods

[The item dispatcher](../theories/Runtime/Subscript.v) refines the lookup and mutation relations. The [Iris laws](../theories/Iris/Subscript.v) derive the existing generic item-read, assignment and deletion contracts under the primitive binding specifications. An exact dictionary can still supply its direct optional lookup. Attribute and direct dictionary writes retain the base model's behavior.

## Which key reaches the method

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L150-L288) gives a mapping handler priority. It receives the original key object, even if that object also supports index conversion.

| Path | Observable behavior |
| --- | --- |
| Mapping read or write | Invoke the handler with the original key |
| Sequence read | Require an item handler and an indexable key, then convert the key |
| Sequence write or deletion | When the sequence table exists, convert an indexable key even if the assignment handler is initially absent |
| Class subscription | Use the generic alias operation for `type`, otherwise perform optional `__class_getitem__` lookup, call an enabled result and release it |

Conversion precedes a fresh dispatch through the [integer-indexed API](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L1875-L1990). That operation first checks availability, then adds the length once to a negative index if a length slot exists. The adjusted value can remain negative. The [equivalence proof](../theories/Runtime/IndexDispatch.v) also establishes that a representable index stays representable after adjustment.

[Python sequence wrappers](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9294-L9334) box the adjusted integer before looking up the special method. The [method rules](../theories/Runtime/MethodItems.v) and [ownership proofs](../theories/Iris/MethodItems.v) keep the temporary key through target release. If the setter or deleter succeeds, the wrapper drops the key before dropping the method result. An exception survives key cleanup. [Mapping assignment](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9370-L9395) skips the key box. Any successful method result is discarded, including `NotImplemented`.

## An assignment that installs its own method

In [a concrete example](../theories/Runtime/ItemInstall.v) the receiver initially lacks an assignment method. The key's `__index__` installs a setter and deleter and returns −3. A length call replaces the getter and returns 2. The setter receives −1, returns that same integer object and sees its receiver as the assigned value. Subsequent mapping reads and deletion pass the original key.

The [Iris graph proof](../theories/Iris/ItemInstall.v) tracks the three class updates, independent loans for the aliased arguments and both references to the boxed key. Discarding the setter result restores the initial root multiset. The subsequent mapping read contributes one new root for the original key. A separate indexed read returns the key box itself and preserves its result root across temporary cleanup.

Generated client proofs specialize [assignment and deletion](../examples/mutation/Installed.v), [mapping lookup](../examples/lookup/Installed.v) and [sequence lookup](../examples/indexed/Installed.v). Native tests cover [installation and release](../examples/mutation/check_mutation.py), [class subscription](../examples/lookup/check_lookup.py) and [getter replacement](../examples/indexed/check_indexed.py). The semantics parameterize index conversion, slot availability and invocation. Applying these proofs to a runtime requires establishing those bindings, including that the selected slot is safe to call after a length callback.
