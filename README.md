# Snakiris

This first slice models completed calls to Python 3.13's Limited API
`PyObject_Size` from a single thread with a live receiver and a clear
exception indicator. The C client in `examples/length.c` forwards the result
and exception. The same file defines a heap type with an immutable length
slot that returns seven.

Check the protocol lemmas with Coq 8.16.1:

```sh
coqc theories/Length.v
```

`size_result` covers successful and exceptional returns. `size_known_seven`
specializes dispatch when lookup selects a handler with a known result and
effect. Object identity, slot representation, and callback language are
parameters. The invocation relation summarizes a completed callback,
including nested effects on the world. Lookup selects the effective length
operation, abstracting over sequence and mapping dispatch.

The proofs cover the abstract return protocol. Safety during a callback,
reference ownership, verification of the C bodies in Caesium, and a linking
theorem for a concrete runtime are open.
