From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Finalizers DirectFinalization FinalizerRead.
From SnakeEyes.Iris Require Import Ownership Finalizers FinalizerRead.
From SnakeEyes.CAPI Require Import Status Unary.
From SnakeEyes.Examples.GC Require Import Proof.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck GCType GCLinks
  GCParticipation GCObserveBits GCObserve GCFinalizerRead FinalizerMark
  FinalizerGate FinalizerDispatch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section View.
  Context `{!refinedcG Σ} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable x : Id.
  Variable p t : loc.
  Variable fn : addr.
  Variable flags : Z.
  Hypothesis Hgc : have_gc flags = true.
  Variable client api : loc.
  Variable env : participation_env.
  Variable test as_gc : loc.

  (* The callback owns an additional tp_is_gc loan. The type pointer,
     tp_flags and previous-link word come from the existing finalizer
     view and go back into that same view. *)
  Definition no_inquiry t :=
    ptr_field t GCObserveCode.struct__typeobject "tp_is_gc" (pointer None).
  Local Notation view k := (finalizer_view p t (Some fn) flags k).
  Local Notation entries := (observation_entries IsFinalized api env test as_gc).

  Lemma borrow k :
    no_inquiry t -∗ view k -∗
    inquiry_view p t flags None ∗ bit_cell IsFinalized p k ∗
    (inquiry_view p t flags None -∗ bit_cell IsFinalized p k -∗
      no_inquiry t ∗ view k).
  Proof.
    rewrite /inquiry_view /finalizer_view /finalizer_resources /finalizer_flags Hgc /=.
    iIntros "Hslot (Hp & Hfn & Hflags & Hlink)".
    iSplitL "Hp Hflags Hslot".
    { iFrame "Hp Hslot". done. }
    iFrame "Hlink". iIntros "(Hp & Hflags & $) Hlink". by iFrame.
  Qed.

  Theorem wp_view w k :
    bit_value IsFinalized k = value IsFinalized w x ->
    fntbl_entry client (observe_client IsFinalized api) -∗ entries -∗
    no_inquiry t -∗ view k -∗ root γ x -∗ stored γ κ w -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some (bool_code (value IsFinalized w x))⌝ ∗
      evidence κ w x (value IsFinalized w x) ∗
      no_inquiry t ∗ view k ∗ root γ x ∗ stored γ κ w }}.
  Proof.
    iIntros (Hbit) "Hfn Hentries Hslot Hview Hx Hs".
    iDestruct (borrow with "Hslot Hview") as "(Hview & Hlink & Hclose)".
    iPoseProof (wp_physical_read γ κ x p t flags Hgc IsFinalized k
      client api env test as_gc w Hbit with "Hfn Hentries Hview Hlink Hx Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hview & Hlink & $ & $)".
    by iApply ("Hclose" with "Hview Hlink").
  Qed.
  (* On direct entry, the gate that let tp_finalize run supplies the
     physical zero. The logical mark is set only after the method. *)
  Theorem wp_direct w k :
    skip_finalizer flags k = false -> eligible w x ->
    fntbl_entry client (observe_client IsFinalized api) -∗ entries -∗
    no_inquiry t -∗ view k -∗ root γ x -∗ stored γ κ (enter w x) -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some 0 ∧ ¬called (enter w x) x⌝ ∗
      no_inquiry t ∗ view k ∗ root γ x ∗ stored γ κ (enter w x) }}.
  Proof.
    iIntros (Hgate Hentry) "Hfn Hentries Hslot Hview Hx Hs".
    rewrite /skip_finalizer Hgc /= in Hgate.
    have Hbit := read_armed (enter w x) x (proj1 (entered _ _ Hentry)).
    iPoseProof (wp_view (enter w x) k (eq_trans Hgate (eq_sym Hbit))
      with "Hfn Hentries Hslot Hview Hx Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite Hbit) in "H". iDestruct "H" as "(%Hv & %Honce & $)". done.
  Qed.

  (* The same masked previous link can be queried during a cyclic
     callback or after a direct return. The persistent mark may have
     been obtained in an earlier world. *)
  Theorem wp_marked w k :
    fntbl_entry client (observe_client IsFinalized api) -∗ entries -∗
    Finalizers.finalized κ x -∗ no_inquiry t -∗ view (marked_link k) -∗
    root γ x -∗ stored γ κ w -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 1 ∧ ¬armed w x⌝ ∗
      no_inquiry t ∗ view (marked_link k) ∗ root γ x ∗ stored γ κ w }}.
  Proof.
    iIntros "Hfn Hentries #Hdone Hslot Hview Hx Hs".
    iDestruct (stable γ κ w x with "Hs Hx Hdone") as %[Hbit Honce].
    iPoseProof (wp_view w (marked_link k) (eq_trans (finalized_marked k) (eq_sym Hbit))
      with "Hfn Hentries Hslot Hview Hx Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & _ & $)".
    by rewrite Hbit in Hv.
  Qed.
End View.
