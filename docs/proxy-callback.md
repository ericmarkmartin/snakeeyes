# Running the proxy callback example

The [lookup contracts](proxy-lookup.md) admit implementations over a graph
of reserved objects. The example starts with a miss, runs a callback that
inserts a marker before raising, and reads the new marker through the same
receiver. The result aliases the key. The last step releases only the extra
reference obtained by the lookup.

## What is proved

* `Runtime/LookupProgram.v` defines a deterministic set of operations
  for reading the route, probing a dictionary, constructing an exception,
  invoking a custom slot and handling the result. The theorems
  `read_at`, `optional_at` and `check_at` prove the exact computed
  outcomes and worlds for the existing relations.
* `Iris/ProxyDispatch.v` derives the dispatch rules from an item probe,
  a missing-key constructor, a fallback and a cleanup operation.
  `Iris/LogicalLookup.v` and `Iris/RunLookup.v` publish handles and
  expose the actual status and ownership at known exits.
* `Iris/PoolCall.v` supplies reusable transitions over an exclusive
  world and an authoritative object graph. Success can acquire a result
  root. Failure installs the exception root in the indicator. Clearing
  and reporting drop that root. Discarding a hit consumes a result root.
  The iterable constructor example also uses this machinery.
* `Iris/LookupProgram.v` implements the three public item operations
  under both presence policies. `Iris/ProgramRun.v` proves the resulting
  state updates for any such program whose object identities are all live.
  The logical bindings have realization proofs, so the state updates do
  not depend on a postulated external call.
* `Runtime/ProxyCallback.v` supplies the finite graph and callback program.
  The classifier reads the exception class and its order. The subclass
  used by the hash callback has a checked C3 order with `KeyError` as a
  base. The graph includes edges to the backing mappings and reserves a
  marker even before the marker becomes visible.
* `Iris/ProxyCallback.v` proves the concrete status, indicator, handles and
  roots for ordinary failures, both optional exits on the callback error,
  custom subscripting and failure while manufacturing a missing-key error.
  `Iris/ProxyRun.v` bootstraps the graph and chains calls through the
  observable mutation. `from_empty` starts with an empty event log and
  proves both receiver cases. `pending_hash` exercises checked lookup on
  the dictionary with a pending callback exception at return.
* `examples/lookup/Callback.v` applies the same computations to generated
  Caesium clients, under the C API contracts. Connecting these logical
  implementations to actual C calls would require a representation and
  interoperability proof.

## Profile

The example records effects in a newest-first event log. It treats the
marker as a preallocated slot and uses that log to determine visibility.
The script supplies hashing, error construction and reporting effects.
The graph is fixed, with all result and exception identities already live.
[Proxy storage](graph-proxy.md) separately models allocation, live table
edits and retirement. The event script makes no assertion about a native
hash table layout or garbage collection schedule.
