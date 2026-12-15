# Binding a method and calling it

[Runtime/Methods.v](../theories/Runtime/Methods.v) separates selecting
a descriptor, binding it, calling the resulting target and releasing the
temporary. It builds on [class and instance lookup](attributes.md).

A method target consists of a callable and an optional leading argument.
The following instance-side cases follow the [Python descriptor guide](https://docs.python.org/3.13/howto/descriptor.html#kinds-of-methods).
Here `x` is an instance of `C` and the caller supplies one argument `a`.

| Selected class entry | Effective call |
| --- | --- |
| Function `f` | `f(x, a)` |
| `staticmethod(f)` | `f(a)` |
| `classmethod(f)` | `f(C, a)` |
| Custom descriptor whose getter returns `g` | `g(a)` |
| Object `d` without a getter | `d(a)` |

An inherited class method still receives the receiver's dynamic class.
The ordinary getter path can raise or change the world before the
callable is invoked. `named_descriptor` connects this path to a generic
attribute read when the lookup rules select a getter. `manager_descriptor`
proves the same binding relation for [context manager](context-managers.md)
special lookup, which skips instance attributes.

A binding may justify a `direct_plan` for an immediate call. This requires
evidence that skipping a separate binding operation is valid for that
descriptor and receiver, including possible allocation and callback
effects. The graph edges alone do not provide that evidence. For example,
the pinned [CPython method lookup](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L2537-L2556)
can keep the receiver separate for a method descriptor and supply it at
call time. Arbitrary descriptors use the getter path.

## Ownership and composition

[Iris/Methods.v](../theories/Iris/Methods.v) represents a captured
target with independent roots for the function and any leading argument.
`materialize_method` allocates a wrapper with both strong edges before
releasing those roots. `retain_and_retire_method` extracts them before
retiring an otherwise unreachable wrapper. `aliased_method_roundtrip`
starts from an empty interpreter, uses one object for both roles and
recovers two live roots after retirement.

The [Iris effect rules](../theories/Iris/Effects.v) compose bindings against
[Runtime/Effects.v](../theories/Runtime/Effects.v). `run_chain` calls the
next binding only on success. `run_cleanup` releases a temporary after
either outcome. Both carry the actual post-call world forward.

For a Python-defined `__len__`, `implement_method_size` proves the shared
size contract from dispatch, descriptor preparation, function invocation,
target release, result conversion and the missing-slot contract. A
successful call leaves an owned result for the converter after target
release. The converter is responsible for index conversion, bounds,
exceptions and releasing the result. A failed call runs cleanup and
skips conversion.

`run_function_length` applies the existing class-length rule to a known
function. It needs fractional facts about the receiver and its class,
a justified direct plan and separate facts about the body called with
`[x]`, cleanup and conversion. It needs no fact about an instance
attribute also named `__len__`.
