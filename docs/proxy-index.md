# Reading a live dictionary through a proxy

A self-referential dictionary can yield a new handle to itself through a
read-only proxy. That handle lets a caller keep the dictionary alive across
deletion of the self-reference and release of the proxy. The proxy alone
never grants a write permission to the table.

## Checked sequence

`Iris/IndexExample.v` starts from the graph in `Runtime/IndexExample.v`.
The key is object 11, the backing dictionary is 14, the new proxy is 18
and the missing-key exception is 20.

1. Allocate a proxy and release the direct dictionary handle.
   `via_proxy` proves that 14 has no external root and is still marked.
2. Ask for presence. The temporary result keeps 14 alive during the call.
   The exact root multiset is restored on return.
3. Read the value through the proxy. The same identity 14 now has a new
   external root. The caller separately holds a table write permission.
4. Delete the self-reference. Optional lookup through the existing proxy
   now returns absence with a clear indicator. Ordinary subscripting
   leaves the reserved missing-key exception pending.
5. Retire the proxy using the isolated-object rule.
   `acquire_edit_retire` retains the external dictionary root and the
   key root, the edited table, the retired proxy identity and the pending
   exception. The graph still contains a live dictionary.

## Rules behind the example

`Runtime/ProxyIndex.v` instantiates [item dispatch](proxy-callback.md) for
the dictionary storage model. Its world pairs the table snapshot with
the exact multiset of base roots. The pending indicator contributes a
separate root. A hit inserts one occurrence of the returned identity.
The presence path removes that occurrence, also when the value aliases
an existing root.

`Iris/IndexState.v` joins the proxy allocator's counted state to a
separate error reserve. `Iris/ProxyIndex.v` reads authoritative table
storage, proves successful results live from table consistency and graph
closure, then calls the graph publication, clearing and release rules.
`Iris/IndexLookup.v` supplies the getter, optional lookup and presence
contracts. `Iris/LogicalRun.v` specializes these contracts at known
answers for both the callback and storage implementations.
`Iris/IndexRun.v` establishes the concrete graph updates and actual
returned handles.

`examples/lookup/Storage.v` specializes generated C clients against
the same relations. The C API implementations remain assumptions there.
The native regression in `examples/lookup/check_lookup.py` recovers a
backing dictionary after deleting its original handle, removes its
self-reference and checks both miss behaviors and the surviving handle.

## Profile

The verified storage path uses one proxy layer over an exact dictionary,
the linear table with identity keys, reserved exceptions and deferred
collection. Unsupported source slots return the reserved type error.
The reporting policy clears the error with no additional modeled effects.
[Callback dispatch](proxy-lookup.md) separately covers reentrant hash
errors, custom mappings and effectful reporting. [Proxy allocation and
lifetime](graph-proxy.md) describes the single fresh slot and isolation
requirement for retirement.
