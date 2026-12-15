# Optional lookup and presence

A missing attribute, a missing mapping key and the end of an iterator all
have a successful absent result. The corresponding exceptions differ.
`Runtime/ExceptionFilter.v` and `Iris/ExceptionFilter.v` share an operation
that tests a pending exception, clears only a match and preserves every
other error. A direct success or miss bypasses the test. Clearing can run
code, so the caller receives the world left by that cleanup.

## Choosing the operation

`Runtime/FilteredLookup.v` proves that filtering the ordinary getter is
equivalent to `via_slot` in `Runtime/Lookup.v`. The caller chooses a
classification function that includes the relevant exception subclasses.
An optional lookup can also use a direct probe. On CPython 3.13.15, an
exact dictionary uses `PyDict_GetItemRef`. A key whose hash raises
`KeyError` causes an error on that path. A mapping subclass using the
ordinary subscription slot can turn the same exception into absence.
These routes are separate in `Objects/abstract.c`. The specialized
attribute routes are in `Objects/object.c`.

`Iris/FilteredLookup.v` derives the optional operation from a route test,
a direct probe, a getter, an exception test and a clearing operation.
`item_get_exact` connects the getter to the subscript proofs.
`Iris/ClassLookup.v` uses the same optional operation for
`__class_getitem__` and reflected method comparison. The latter first
chooses the operand's class. The argument loan must be returnable even
after class mutation. The class fact only concerns the entry world.

## Ownership and the binding

A successful hit supplies a separate root, including when the result
aliases the receiver or key. The input permission can represent two
independent loans or a joint loan. `Iris/LookupExport.v` returns the loan
and consumes the result root in a publisher. A miss and an error both
publish the absent value. A Python `None` object uses the hit case.

`Iris/StatusOutput.v` keeps the status alongside the published value.
`CAPI/StatusOutput.v` proves equivalence to the existing C contracts. The
C binding supplies the uninitialized pointer slot and proves that it is
written even on failure. The language-independent operation does not
need a pointer layout. A runtime implementation still needs to implement
the leaf operations and establish the binding for its actual calls.

## Presence checks

`Iris/LookupPresence.v` consumes a hit before returning true. On an error
the checked operation preserves the exception. The reporting operation
calls the unraisable hook and returns false in the world left by the
hook. A successful miss returns false without invoking the hook.
The discard and reporting protocols both admit reentry.

`examples/lookup/Filtered.v` specializes the generated clients to cleanup
after a missing exception, a released hit and the two outcomes for a
failing exact-dictionary key callback. The native tests reenter the
checked operation from a missing exception's destructor, the destructor
of a successful value and `sys.unraisablehook`.
