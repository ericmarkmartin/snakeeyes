# PySequence_Fast

`Runtime.FastInput.split_slow` decomposes the existing `fast_slow`
relation into checked iterator acquisition, list conversion with release,
and the exact-list result check. Both directions hold for arbitrary
worlds and exception types. `FastInput.model` uses the same sequence
slots, feature checks, exact-type tests and replacement relation as its
base, with the iterable path supplied by a
[list conversion](mapping-methods.md).

For an exact list or tuple, the implementation must return its own root
for the input. Otherwise the first `PyObject_GetIter` is the only step
whose matching error triggers the supplied diagnostic. The service
borrows both the object and the message until the call returns. The first
iterator is owned independently and released after list construction on
both exits.

`Iris.FastInput.implementation` derives the existing language-neutral
`fast_spec` from those services and a result-shape proof. The realization
lemmas compose providers that can actually return the resources described
by the logical bindings. `examples/sequence/Fast.v` proves the C wrapper
preserves the receiver and C string through all three slow cases.

The native regression in `check_sequence.py` exercises a tuple subclass
whose first iterator returns another iterator. It checks reference counts,
acquisition order, diagnostic selection, and release. The length hint has
its own exception rules. A `TypeError` raised by calling
`__length_hint__` selects the default estimate. Returning an invalid
object instead raises a validation error. Neither case invokes the
first-acquisition diagnostic.
