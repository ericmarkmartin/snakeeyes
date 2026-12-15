# Building sets from an exact tuple

`PySet_New` and `PyFrozenSet_New` now have graph implementations for
two inputs. The null pointer supplies no items, as in the
[empty constructor](set-factory.md). An exact tuple supplies its
items in order. The tuple's class must be the class designated for
built-in iteration. An implementation accepting arbitrary iterables
must additionally account for iteration callbacks. The pure model
delegates those inputs to its supplied collection model.

## Who owns each item

`TupleSnapshot` reads the input through an object fact at a caller
chosen fraction. The class and payload must agree with the current
object graph. Graph closure makes each item live. The binding
acquires one root per occurrence, so the tuple `(x, x, y)` supplies
two independent pins for `x`. The caller keeps its tuple loan.

`Iris/TupleSet.v` first attempts to allocate an empty destination.
On exhaustion it returns the allocation error immediately. On success
it keeps the destination reference private while reading the input
and running `Iris/SetFold.v`. That loop calls the internal insertion
binding from the [linear set implementation](set-storage.md) and
releases each temporary pin after use. A new key contributes one
strong edge. A duplicate contributes no extra edge. The public client
receives its result root only after the loop has completed. The
frozenset class admits this internal construction, while the public
mutation rules still require a mutable receiver.

This is a finite profile with a common hash for every key, identity
equality, infallible growth and deferred collection. The proof
therefore needs neither a hash callback nor an error path during
population. A runtime with fallible hashing, equality or table growth
would also have to clean up an incomplete table.

## Results

`Runtime/SetFold.v` shows that lookup in the resulting set agrees with
membership in the source list. The resident keys are a permutation
of the list after duplicate identities are removed. The insertion
order of the table stays private. Allocation and writes preserve all
other graph records, including the input tuple.

`Runtime/TupleSetCount.v` and `examples/collections/TupleSet.v` show
that the generated size clients return the number of distinct identities
when the source length fits in `Py_ssize_t`. The C proofs keep the
source live and account for the final release of the temporary set.
The size is read before the release, so a finalizer can change the
resulting world without changing the integer already recorded.

`Iris/TupleSetExample.v` starts with a finite graph and no roots.
The tuple contains eight occurrences of five identities. One identity
also serves as the reserved exception. The proof executes both
constructor profiles, checks that the fifth insertion changes the
table allocation token, and retries after dropping the result.
The input and a separate key root remain usable while that same key
is the pending exception.

The native checks in `examples/collections/check_collections.py` give
each key a constant hash and use the same tuple pattern. They check
reference counts before and after release and the order of hash calls
on CPython. A tuple subclass whose iterator yields only the first
object twice produces a single-element set. That case explains the
class restriction on the direct graph rule.
