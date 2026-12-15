# Returning the displaced list item

The [generated client](../examples/indexed/indexed.c) implements
`client_list_exchange(list, index, value)`. It takes a strong reference
to the old item, retains the incoming value and passes that extra
reference to `PyList_SetItem`. The caller keeps its original value
reference. This permits the incoming value, old item and list to share
one identity.

## Control flow

If `PyList_GetItemRef` fails, the client returns its null result with
the exception pending. The retain and setter are skipped. A hit fixes
both the selected identity and the validity of the index. The retain
changes ownership without changing the modeled world. Under the
exclusive runtime protocol, that same index is therefore still valid
when the setter runs. The C code defensively releases its saved
reference on setter failure. The proof excludes that branch, so the
client theorem requires no decrement contract.

The protocol assumes no concurrent mutation between the read and the
write. The operation offers no atomic exchange guarantee to
independent threads.

## Release and reentry

[Runtime/ListExchange](../theories/Runtime/ListExchange.v) specifies
the committed list just before release of its old edge. It leaves the
effect of releasing that edge to the runtime. The caller's separately
acquired reference survives this step. On a deferred release, the
committed state is also the final state.

[Iris/ListExchange](../theories/Iris/ListExchange.v) composes the
read, retain and consuming set contracts.
[CAPI/ListExchange](../theories/CAPI/ListExchange.v) applies that
composition to the pointer and status tests, including the local
variable preserving the first return value. [Proof.v](../examples/indexed/Proof.v)
checks the translated body and derives separate hit and miss rules.

## Executable graph profile

[GraphListExchange](../theories/Iris/GraphListExchange.v) instantiates
all three operations on the [shared list store](graph-list.md). Its
counted rule adds one external root on success or installs the reserved
exception on error. [Exchange.v](../examples/indexed/Exchange.v)
specializes the generated C theorem to the same deterministic result
and graph, assuming the C entry point contracts in the deferred
profile. This does not establish a physical memory representation for
that logical graph.

One example retries after clearing the error and replaces an item
with itself. Another creates a cycle, obtains a second root on the
list via exchange and spends both list roots before reclaiming the
cycle. The first displaced item survives. The native tests also
check reference counts, direct access on a list subclass, signed
index bounds and the finalizer delayed by the returned reference.
