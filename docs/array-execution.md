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

## Total evaluator and arbitrary finite inputs

`Runtime.ArrayEvaluation` turns an array worker into a total Rocq
function when each successful transfer strictly decreases a natural
number rank. The rank is measured after the initial allocation. A
successful next step must decrease it, so one extra step suffices for
exhaustion or failure. The option returned by the bounded evaluator is
eliminated by a proof. No timeout or fallback appears as a runtime
exception.

`Runtime.ArrayExecution` instantiates this result for the
[finite source](array-source.md). The rank is the number of unconsumed
occurrences. The bound is independent of the initial length estimate,
the number of capacity changes and the number of distinct objects in
the input. For any failure mode, estimate, array kind and starting
world, `executed` gives both directions of the equivalence between
`collect_iterator` and the computed answer. This includes the release
of a partial list after an error.

`ArrayOrder.ordered` proves that successful execution preserves every
occurrence in order, exhausts the input and preserves previously
retained objects. `ArrayAvailable.exact_output` proves success for
arbitrary finite inputs when reads and resizing are available. This
is the mathematical allocator profile with unbounded natural
capacities. A target with finite allocation or representability limits
must account for those limits in its own allocator.

`Iris.ArrayExecution.construct` initializes a reserved object graph
and executes the collection service. It gives the source and result
handles, the updated world, and one root per installed occurrence.
Aliasing an identity does not merge its roots. This fixture uses one
snapshot and reserved identities. It makes no global freshness claim.

`examples/collections/Finite.v` derives the generated C client proofs
for both `PySequence_List` and `PySequence_Tuple`. The proofs assume
the corresponding C API contract. `wp_finite` computes the success or
exception result. `wp_ordered` gives a new reference with the original
input contents when the storage and iteration services succeed.
