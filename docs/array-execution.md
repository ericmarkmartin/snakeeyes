# Running a complete finite sequence conversion

The [capacity model](array-program.md) supplies deterministic list and
tuple workers. `Iris/ArrayBound.v` reads a per-call budget from the world
before entering a bounded worker. It proves a general rule requiring
an admissible budget, an initially smaller rank and a decrease on each
continuation. The bound can depend on the input and the world after the
callbacks have run.

`Iris/ArrayClient.v` implements the surrounding constructor with the
same owned roots and exception indicator as the worker. For this finite
source, the rank is the number of remaining input occurrences. A budget
one greater than that rank allows the final read to detect exhaustion.
The user-provided length estimate can be zero or inaccurate. It affects
storage allocation only.

`Runtime/ArrayEnd.v` proves that every successful construction leaves
the new result visible with the correct array kind. The proof tracks the
last construction start through reads, changes of capacity and writes,
then checks that delivery published the resulting identity. A failed
operation does not manufacture a successful handle.

`Iris/ArrayEnd.v` combines these results with logical handle publication
for the selected iterable branch. It takes the source reference, runs
the constructor and recovers the caller's reference on either exit.
The `construct_tuple` and `construct_list` examples initialize a closed
object pool, then recover the new result and the three references that
back its slots. Two slots have the same identity and the third contains
the iterator, whose separate temporary reference has already been
released. The failure examples distinguish cleanup of an unpublished
list from a consuming resize whose service retains an item reference.

This is a realizable Iris implementation of a finite profile with
reserved object identities and a logical state cell. The C client proofs
and the logical constructor meet at the collection relation. Proving
that a particular compiled runtime implements the binding still requires
its own representation and linking proof.

[Reusing a finite source](array-source.md) strengthens the selected
branch proof to the generic collection contract for a known source.
The same caller drains a tuple, releases the snapshot and then builds
an empty list from the exhausted input.
