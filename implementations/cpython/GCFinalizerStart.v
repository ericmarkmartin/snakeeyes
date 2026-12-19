From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Finalizers.
From SnakeEyes.Iris Require Import Ownership Finalizers FinalizerRead.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.Examples.GC Require Import Proof.
From SnakeEyes.CPython Require Import ReferenceCode Increment ReferenceCounts
  GCLinks GCParticipation GCObserveBits GCObserve GCFinalizerView
  FinalizerCode FinalizerMark FinalizerGate FinalizerDispatch.

Local Open Scope Z_scope.

(* Consecutive helper calls in the order used by finalize_garbage.
   Scheduling the selected object and entering its method are external.
   The method starts here with the generated client_finalized query. *)
Section Begin.
  Context `{!refinedcG Σ} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Local Notation counts w := (physical_counts ptr outside (graph w) (roots w)).

  Lemma wp_mark_and_retain mark head inc w x k :
    armed w x ->
    fntbl_entry mark (impl__PyGC_SET_FINALIZED head) -∗
    fntbl_entry head impl__Py_AS_GC -∗
    fntbl_entry inc impl_Py_INCREF -∗
    bit_cell IsFinalized (ptr x) k -∗ counts w -∗ finalizer_store γ κ w -∗
    WP call_ptr mark (ptr x) {{ _,
      WP call_ptr inc (ptr x) {{ _,
        bit_cell IsFinalized (ptr x) (marked_link k) ∗
        counts (start w x) ∗ finalizer_store γ κ (start w x) ∗
        Finalizers.finalized κ x ∗ root γ x }} }}.
  Proof.
    iIntros (Harmed) "Hmark Hhead Hinc Hlink Hcounts Hstore".
    iDestruct (world_valid with "Hstore") as %(_ & _ & Hlive).
    iDestruct (expose_count ptr outside _ _ x (Hlive _ Harmed) with "Hcounts")
      as (n _) "[Hword Hclose]".
    iPoseProof (wp__PyGC_SET_FINALIZED with "Hmark Hhead Hlink") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hlink".
    iPoseProof (wp_Py_INCREF with "Hinc Hword") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (_) "Hword".
    iMod (begin_callback γ κ w x Harmed with "Hstore") as "(Hstore & Hdone & Hx)".
    iModIntro. iFrame "Hlink Hstore Hdone Hx". by iApply "Hclose".
  Qed.
  Theorem wp_first_cyclic probe mark head inc client api env test as_gc
      w x t fn flags k :
    have_gc flags = true -> skip_finalizer flags k = false -> armed w x ->
    fntbl_entry probe (impl__PyGC_FINALIZED head) -∗
    fntbl_entry mark (impl__PyGC_SET_FINALIZED head) -∗
    fntbl_entry head impl__Py_AS_GC -∗ fntbl_entry inc impl_Py_INCREF -∗
    fntbl_entry client (observe_client IsFinalized api) -∗
    observation_entries IsFinalized api env test as_gc -∗
    no_inquiry t -∗ finalizer_view (ptr x) t (Some fn) flags k -∗
    counts w -∗ finalizer_store γ κ w -∗
    WP call_ptr probe (ptr x) {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      WP call_ptr mark (ptr x) {{ _,
        WP call_ptr inc (ptr x) {{ _,
          WP call_ptr client (ptr x) {{ r,
            ⌜val_to_Z r i32 = Some 1 ∧ ¬armed (start w x) x⌝ ∗
            no_inquiry t ∗ finalizer_view (ptr x) t (Some fn) flags (marked_link k) ∗
            counts (start w x) ∗ finalizer_store γ κ (start w x) ∗
            Finalizers.finalized κ x ∗ root γ x }} }} }} }}.
  Proof.
    iIntros (Hgc Hgate Harmed)
      "Hprobe Hmark #Hhead Hinc Hclient Hentries Hslot Hview Hcounts Hstore".
    rewrite /skip_finalizer Hgc /= in Hgate.
    iDestruct "Hview" as "(Hp & Hfn & Hflags)".
    iEval (rewrite /= /finalizer_flags Hgc) in "Hflags".
    iDestruct "Hflags" as "[Hflags Hlink]".
    iPoseProof (wp_gc_bit IsFinalized _ _ _ _ with "Hprobe Hhead Hlink") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[%Hv Hlink]".
    iSplit; first by rewrite Hgate in Hv.
    iPoseProof (wp_mark_and_retain _ _ _ _ _ _ Harmed
      with "Hmark Hhead Hinc Hlink Hcounts Hstore") as "H".
    iApply (wp_wand with "H"). iIntros (_) "H".
    iApply (wp_wand with "H").
    iIntros (_) "(Hlink & Hcounts & ([Hs Hfacts] & Htable & %Hlive) & #Hdone & Hx)".
    iPoseProof (wp_marked γ κ x (ptr x) t fn flags Hgc _ _ _ _ _ (start w x) k
      with "Hclient Hentries Hdone Hslot [Hp Hfn Hflags Hlink] Hx [Hs Htable]") as "H".
    { rewrite /finalizer_view /finalizer_resources /= /finalizer_flags Hgc. by iFrame. }
    { by iFrame. }
    iApply (wp_wand with "H").
    iIntros (r) "($ & $ & $ & Hx & Hs & Htable)".
    iFrame "Hcounts Hdone Hx". by iFrame.
  Qed.
End Begin.
