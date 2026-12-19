From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects ContextActions ContextCases ExceptionFields
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership Collection.
From SnakeEyes.CAPI Require Import Unary Binary Memory HandleTable.
Require SnakeEyes.CAPI.ExceptionSlot.
From SnakeEyes.CPython Require Import GCParticipation TuplePushFrame TupleFreeFrame
  TupleReturnCache TupleDropDispatch ExceptionFieldPromote ExceptionArgsWrite
  MemoryTable MemoryFrame MemoryApi RawMemoryCode RawMemoryBlock RawMemoryApi
  ArgumentRelease ArgumentClients ArgumentPayloadFinalize ArgumentPayloadFree ArgumentPayloadCache.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof Counted Disposed.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable e : tuple_drop.
  Variable push : tuple_push.
  Variable py : payload_env.
  Variable t interp : loc.
  Variable b : Z.
  Variable succ pred ty : loc.
  Variable flags k : Z.
  Variable head : loc.
  Variable twice : bool.
  Local Notation ptr := (address tab).
  Local Notation ref x := (ExceptionSlot.owned γ tab (λ _,emp%I) (ptr x) x).
  Local Notation rest := (payload_remainder e push py succ pred ty flags k head).
  Local Notation machine := (argument_run tab e push t interp b succ pred twice rest).

  Definition linked_swap (token : allocation_domain -> loc -> nat -> iProp Σ)
      order client get set drop code cast inc dealloc :=
    (fntbl_entry client (implementation order get set drop) -∗
      exception_reads Args get code -∗ args_writes set cast inc (td_xdec e) dealloc -∗
      tuple_release_entries e push drop dealloc -∗ payload_entries py get set drop inc -∗
      payload_storage_ready py ty flags token tab -∗
      tuple_bucket_cells interp (argument_length twice) k head -∗
      ref src -∗ ref target -∗ Counted.state γ η machine (initial twice) -∗
      WP call_pair client (ptr src) (ptr target) {{ v, ref src ∗ ref target ∗
        Counted.output γ tab (λ _,emp%I) (answer order) v ∗ retired γ old ∗ retired γ payload ∗
        Counted.state γ η machine (issued_live order) }})%I.

  (* Both getter orderings run through the same generated nested setter,
     on either one or two occurrences of the same payload in the old tuple. *)
  Theorem wp_argument_swap_payload token order client get set drop code cast inc dealloc :
    push_base push = ptr 0%nat -> 50 < b -> have_gc flags = false -> 0 ≤ k < 2000 ->
    free_api token ObjectDomain (ap_free py) -∗
    linked_swap token order client get set drop code cast inc dealloc.
  Proof.
    iIntros (Hbase Hb Hgc Hk) "Hfree Hclient #Hget #Hset #Hrelease Hentry Hbody Hbucket Hr Ht Hw".
    iApply (wp_argument_swap γ η tab e push t interp b succ pred twice rest order client get set
      drop code cast inc dealloc Hbase Hb
      with "Hclient Hget Hset Hrelease [Hfree Hentry Hbody Hbucket] Hr Ht Hw").
    iPoseProof "Hrelease" as "[#Hdrop _]".
    by iApply (dispatch_payload e push py succ pred ty flags k head token tab γ η get set
      drop code cast inc dealloc t interp b (argument_length twice) order Hgc Hk with "Hentry Hget Hset Hdrop Hfree Hbody Hbucket").
  Qed.

  Theorem wp_argument_swap_raw token N tbl libc order client get set drop code cast inc dealloc :
    push_base push = ptr 0%nat -> 50 < b -> have_gc flags = false -> 0 ≤ k < 2000 ->
    fntbl_entry (ap_free py) (memory_body (td_runtime e) ObjectDomain FreeOp) -∗
    fixed_allocator N (td_runtime e) ObjectDomain tbl -∗
    fntbl_entry (mem_free tbl) (impl__PyMem_RawFree libc) -∗
    libc_free token ObjectDomain libc -∗
    linked_swap (raw_ticket token) order client get set drop code cast inc dealloc.
  Proof.
    iIntros (Hbase Hb Hgc Hk) "Hapi Htable Hraw Hlib".
    iApply (wp_argument_swap_payload _ _ _ _ _ _ _ _ _ _ Hbase Hb Hgc Hk).
    by iApply (payload_free_raw with "Hapi Htable Hraw Hlib").
  Qed.
End Clients.
