# Default class linearization

[Runtime/C3.v](../theories/Runtime/C3.v) computes the [default Python
method resolution order](https://docs.python.org/3.13/howto/mro.html#the-c3-method-resolution-order).
It merges each parent's effective order and one additional row containing
the direct bases in their declared order. `c3_tail` returns the suffix
after the new class, matching the representation in
[Runtime/Attributes.v](../theories/Runtime/Attributes.v).

The merge chooses the first head that occurs in no remaining tail and
removes it from every row that starts with it. Scanning the flattened
rows works because each non-head occurs in its own row's tail. Each
step strictly decreases the total number of remaining entries. This
matches the ordering rule in [CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L2781-L2848).

* `c3_sound` proves the result has no duplicates, contains exactly the
  input identities and contains each row in order as a subsequence.
* `c3_complete` proves that whenever any duplicate-free common order
  exists, the algorithm finds one. In particular, `c3_conflict` rules
  out failure from a short recursion bound.
* `c3_preserves_bases` and `c3_preserves_parent` specialize the ordering
  theorem. `c3_rejects_duplicates` rules out repeated direct bases.

## Class publication and lookup

[Runtime/ClassOrder.v](../theories/Runtime/ClassOrder.v) defines
`default_order` for a particular class, heap and table of effective
orders. Existing parent orders are inputs. They need not themselves
have been computed by C3. As in ordinary class lookup, each such
order starts with the class itself. A runtime can supply a custom
[metaclass order](https://docs.python.org/3.13/reference/datamodel.html#type.mro)
without claiming `default_order` for that class.

[Iris/C3.v](../theories/Iris/C3.v) publishes a prepared class record and
hands out a root and the new class fact. The fresh class cannot occur in
its own ancestry because its parents' orders already consist of live
classes. Publishing a fresh class or instance preserves existing order
evidence. `retain_class_order` pins all the identities across a callback.
A lookup in the new world still needs current evidence.

In `diamond_method` the left and right parents share an ancestor. The
left parent inherits its field from this ancestor. The right parent
defines the field directly. On an instance of the child the proof
selects and roots the right parent's value, because C3 postpones the
ancestor until both parents have been checked.

## API contract bridges

[Runtime/C3Types.v](../theories/Runtime/C3Types.v) and
[Iris/C3Types.v](../theories/Iris/C3Types.v) specialize existing class
construction and module queries. A binding using `installs_default` must
justify the default order on successful installation, the selected bases
and the stability of the parent orders it used across callbacks.
`run_c3_creation` then pins down the resulting suffix. For an admissible
request with inconsistent parents, `run_c3_conflict` proves that some
exception is pending. An earlier failure can determine which exception.
`run_c3_module` uses the same order to recover the first matching
inherited module as a borrowed result.
