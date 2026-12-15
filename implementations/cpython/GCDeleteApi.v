From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Memory.
From SnakeEyes.CAPI Require Import GC Memory.
From SnakeEyes.Examples.GC Require Import Proof.
From SnakeEyes.CPython Require Import SequenceCheck GCType GCLinks GCObserveBits GCControlState
  GCDeleteFrame GCDeleteCount GCDeleteBlock GCDeleteMemory MemoryTable MemoryFrame
  MemoryApi RawMemoryCode RawMemoryBlock RawMemoryApi.

Local Open Scope Z_scope.

(* A single untracked object awaiting final storage release. The first
   component records absence or the object's current finalized bit. *)
Definition disposal_model : gc_model (option bool * Z) unit := {|
  header := λ w _, GCBits false <$> w.1;
  protocol := λ _ s b after, is_Some (payload s).1 ∧ b = true ∧ after = s;
  relink := λ _ _ _ _, False;
  dispose := λ _ w after, is_Some w.1 ∧ after = (None, after_delete w.2)
|}.

Section Disposal.
  Context `{!refinedcG Σ} {E : Type}.
  Variable e : control_env.
  Variable t interp p ty : loc.
  Variable flags : Z.
  Variable rest : bool -> bool -> option E -> iProp Σ.

  Definition disposal_cells (status : option bool) : iProp Σ :=
    match status with
    | None => emp
    | Some done =>
        delete_type p ty ∗ link_cell (gc_head p) NextLink (Numeric 0) ∗
          ∃ prev, ⌜bit_value IsFinalized prev = done⌝ ∗ link_cell (gc_head p) PreviousLink prev
    end%I.

  Definition disposal_runtime (s : gc_state (option bool * Z)) err :=
    (gc_context e t interp ∗ allocation_count interp (payload s).2 ∗
      collector_flags ty flags ∗ disposal_cells (payload s).1 ∗
      rest (enabled s) (collecting s) err)%I.

  Definition drained token h (_ : unit) :=
    (⌜h = p⌝ ∗ teardown token p flags)%I.

  Theorem wp_delete_api token d api :
    feature flags 16384 = true ->
    delete_entries e d api -∗ free_api token ObjectDomain (object_free d) -∗
    delete_api disposal_runtime disposal_model (drained token) api.
  Proof.
    intros Hgc. iIntros "#Hentries #Hfree !>" (h x [on busy [status n]] err Hready)
      "[-> Hblock] (Hctx & Hcount & Hflags & Hcells & Hrest)".
    destruct Hready as [done_before Hready]. destruct status as [b|]; last discriminate.
    iDestruct "Hcells" as "(Htype & Hnext & Hprev)". iDestruct "Hprev" as (prev _) "Hprev".
    iPoseProof (wp_PyObject_GC_Del _ _ _ _ _ _ _ _ _ _ _ Hgc
      with "Hentries Hfree Hctx Hcount Htype Hflags Hblock Hnext Hprev") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hctx & Hcount & Hflags)".
    iExists (GCState on busy (None, after_delete n)). iSplit; last by iFrame.
    iPureIntro. exists (None, after_delete n). split; last done.
    split; last done. by exists b.
  Qed.

  Theorem wp_delete_client token d client api :
    feature flags 16384 = true ->
    fntbl_entry client (Code.impl_client_gc_del api) -∗ delete_entries e d api -∗
    free_api token ObjectDomain (object_free d) -∗
    delete_api disposal_runtime disposal_model (drained token) client.
  Proof.
    iIntros (Hgc) "Hclient Hentries Hfree". iApply (wp_delete with "Hclient").
    by iApply (wp_delete_api _ _ _ Hgc with "Hentries Hfree").
  Qed.

  Theorem wp_delete_client_raw token d client api N runtime table libc :
    feature flags 16384 = true ->
    fntbl_entry client (Code.impl_client_gc_del api) -∗ delete_entries e d api -∗
    fntbl_entry (object_free d) (memory_body runtime ObjectDomain FreeOp) -∗
    fixed_allocator N runtime ObjectDomain table -∗
    fntbl_entry (mem_free table) (impl__PyMem_RawFree libc) -∗
    libc_free token ObjectDomain libc -∗
    delete_api disposal_runtime disposal_model (drained (raw_ticket token)) client.
  Proof.
    iIntros (Hgc) "Hclient Hentries Hfree Htable Hraw Hlib".
    iApply (wp_delete_client _ _ _ _ Hgc with "Hclient Hentries").
    iApply (wp_free_api with "Hfree Htable"). by iApply (wp_raw_free with "Hraw Hlib").
  Qed.
End Disposal.
