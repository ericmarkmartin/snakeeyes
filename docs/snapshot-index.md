# Keeping an item from a temporary list

`client_snapshot_at` converts an iterable with `PySequence_List`, takes
a strong reference with `PyList_GetItemRef` and releases the temporary
with `Py_DecRef`. An error during conversion returns immediately. A
failed lookup still releases the list with the exception pending.

## Generic proof

The `snapshot_at` relation in `Runtime/SnapshotIndex.v` sequences the
three effects. It reads the list in the world reached by conversion,
so iterator callbacks can affect both the input and the result. A
negative index always misses. An implementation supplies the effect
of reporting an out-of-bounds index. The release can reenter and is
given the pending exception, if any.

The read requires access to the elements of the returned list.
`readable_exact` derives this precondition when every exact list has
a payload in the array model. Clients can instead establish it just
for successful conversions of their input. They need no prediction
of a particular number of elements.

`Iris/SnapshotIndex.v` applies the strong read contract to a loan of the
temporary receiver. It retains the new reference across release. The
borrowed address from the pre-release world is discarded. The proof
uses the same generic temporary and exception rules as unary clients.
`CAPI/TemporaryIndex.v` supplies the two-argument Caesium call, stack
and branch proof. `wp_snapshot_at_client` in
`examples/collections/Proof.v` checks the generated body.

## Native checks

`check_collections.py` checks duplicate references, an item that is the
source itself and iteration supplied by a list subclass. A generator
produces two objects observable through finalizers. The unselected
element is released during the call and the selected object survives
until its result reference is dropped. The checks also cover negative,
past-end and maximum-size indices, and a conversion that yields a
prefix before raising. The original conversion exception is preserved.
