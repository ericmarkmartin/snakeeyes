From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Memory Unary.
From SnakeEyes.CPython Require Import Increment CountWord MemoryGC GCHeader GCReference
  ReallocResult UnicodeClass UnicodeJoinText UnicodeNewFrame UnicodeResizePrefix UnicodeMoveFrame
  UnicodeMoveGuard UnicodeMoveRequest UnicodeMoveRestore UnicodeMove UnicodeMoveFields
  UnicodeMoveImage UnicodeMovePack UnicodeMoveUnpack.
Require SnakeEyes.CPython.BytesReallocCode SnakeEyes.CPython.GCNewCode.

Local Open Scope Z_scope.

Section Move.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition um_reference e helper :=
    (fntbl_entry (um_init e) (BytesReallocCode.impl__Py_NewReferenceNoTotal helper) ∗
      fntbl_entry helper (GCNewCode.impl_new_reference (um_runtime e)))%I.

  (* No tracer callback is installed in this specialization. Use
     the extracted _Py_NewReferenceNoTotal wrapper and new_reference
     worker to restore the full count on either allocator outcome. *)
  Lemma um_reset e helper p (R : iProp Σ) :
    um_reference e helper -∗ count_space p -∗ tracer_disabled (um_runtime e) -∗
    (low_count p 1 -∗ upper_half p -∗ tracer_disabled (um_runtime e) -∗ R) -∗
    um_initialize e p R.
  Proof.
    iIntros "[Hinit Hnew] Hcount Htrace Hnext".
    iPoseProof (wp__Py_NewReference with "Hinit Hnew Hcount Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hlo & Hhi & Htrace)".
    by iApply ("Hnext" with "Hlo Hhi Htrace").
  Qed.

  Lemma um_request_from_memory e helper links p new c s n Φ :
    realloc_api (aligned_ticket token) ObjectDomain (um_realloc e) -∗
    um_reference e helper -∗ um_store_entries e links c -∗ tracer_disabled (um_runtime e) -∗
    um_packed token p new c s -∗
    ((tracer_disabled (um_runtime e) -∗ uj_plain token new p c s -∗
       um_nomemory e (Φ (val_of_loc NULL_loc))) ∧
     (∀ r, ⌜r ≠ NULL_loc⌝ -∗ tracer_disabled (um_runtime e) -∗
       ur_prefix token new r c n (take n s) -∗ Φ (val_of_loc r))) -∗
    um_reallocate e p (Z.of_nat n) c Φ.
  Proof.
    iIntros "Hapi Hinit Hstore Htrace (%h & [%Himage %Hfits] & Hraw) Hnext" (v Hv).
    iPoseProof (realloc_result_general with "Hapi") as "#Halloc".
    iPoseProof ("Halloc" $! p v (Some (h ++ um_terminated c s)) (allocation_size c (Z.of_nat n))
      with "[] Hraw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (z) "(%q & [%Hz _] & Hreply)".
    iDestruct "Hreply" as "[[-> Hraw]|(%raw & [%Hnz %Hresize] & Hraw)]".
    - iLeft. iSplit; first done. iDestruct "Hnext" as "[Hfail _]".
      iDestruct (um_intact token p new c s with "[Hraw]") as "[Hcount Hrestore]".
      { iExists h. by iFrame. }
      iApply (um_reset with "Hinit Hcount Htrace"). iIntros "Hlo Hhi Htrace".
      by iApply ("Hfail" with "Htrace (Hrestore Hlo Hhi)").
    - destruct (val_of_to_loc _ _ Hz) as [->|[_ Heq]]; last contradiction.
      iRight. iExists q. iSplit; first done.
      iAssert (loc_in_bounds q 0) as "#Hb".
      { iDestruct "Hraw" as "[_ Hdata]". by iApply heap_mapsto_loc_in_bounds_0. }
      iSplitR; first by iApply wp_if_precond_alloc.
      iDestruct "Hnext" as "[_ Hnext]".
      iDestruct (um_unpack _ _ _ _ _ _ _ _ Himage Hfits Hresize with "Hraw") as
        "(Hcount & Hfields & Hclose)".
      iApply (um_reset with "Hinit Hcount Htrace"). iIntros "Hlo Hhi Htrace".
      iApply (um_store_record with "Hstore Hfields"). iIntros "Hrecord".
      by iApply ("Hnext" with "[] Htrace (Hclose Hlo Hhi Hrecord)").
  Qed.
End Move.
