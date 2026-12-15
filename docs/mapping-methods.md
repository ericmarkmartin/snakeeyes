# Mapping methods and list conversion

The three mapping projections share the `method_output_as_list` control
flow in CPython 3.13.15, `Objects/abstract.c`. Exact dictionaries use the
existing dictionary projection. For other receivers the selected method
can change the runtime or raise any exception. Its successful result
supplies a new owned reference.

1. Test the result in the world left by the method. An exact list is
   already the final result. Its reference goes directly to the caller.
   The `items` projection imposes no pair check on a method override.
2. Otherwise call `PyObject_GetIter` on the method result. A matched
   `TypeError` at this step goes through a diagnostic with access to the
   receiver, method name and method result. Both the world and the pending
   error may change. Other errors pass through.
3. Release the raw method result on both exits. On success the iterator
   has its own root, including when it aliases the raw result.
4. Call `PySequence_List` on that iterator in the world left by the
   release, then release the iterator on both exits. Conversion failures
   keep their exception. Successful conversion must supply an exact
   list in the final world.

`Runtime.IteratorAcquisition` and `Iris.IteratorAcquisition` implement
the diagnostic shared with iterator search. `ListConversion` threads a
borrowed or consumed input through the diagnostic and list worker.
`nested_list` plugs in the [iterable construction](array-source.md)
protocol. The iterable path then acquires a second iterator and takes
the hint from the first. The iterators may differ.

`MappingOutput` defines the method relation, proves its Iris implementation
from callback services, and gives a generic collection model preserving
the original dictionary path. `Iris.MappingProjection` connects the
same implementation to graph-backed dictionary projection. The final
exactness obligation on converted results is explicit. A callback
provider must supply its method, first acquisition, diagnostic, conversion
and release proofs. The abstract implementation leaves the exact wording
of a diagnostic to its provider.

`examples/collections/MethodOutput.v` specializes the generated C wrappers
to exact list returns, acquisition failures and two-stage conversion.
The native tests cover all three method names, distinct iterators, hint
selection, release order, and exception identity at each acquisition.
