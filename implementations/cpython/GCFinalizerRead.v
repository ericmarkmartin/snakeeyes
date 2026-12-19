From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Finalizers FinalizerRead.
From SnakeEyes.Iris Require Import Ownership Finalizers FinalizerRead.
From SnakeEyes.CAPI Require Import Status Unary GC.
From SnakeEyes.Examples.GC Require Import Proof FinalizerRead.
From SnakeEyes.CPython Require Import GCLinks GCParticipation GCObserveBits
  GCObserve GCObserveApi.

Local Open Scope Z_scope.

(* The same query has a physical view of the current link and a
   logical view of the graph and registry. Only the link selected by
   the query is required. The type participates without tp_is_gc. *)
Section Read.
  Context `{!refinedcG Σ} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable x : Id.
  Variable p t : loc.
  Variable flags : Z.
  Hypothesis Hgc : have_gc flags = true.
  Variable field : observation.
  Variable k : link.

  Definition site q y :=
    (⌜q = p ∧ y = x⌝ ∗ inquiry_view p t flags None)%I.
  Definition link_state (s : gc_state (finalizer_world Id)) (_ : option Id) :=
    (⌜bit_value field k = value field (payload s) x⌝ ∗ bit_cell field p k)%I.
  Local Notation state := (runtime γ κ link_state).
  Local Notation loan := (borrowed γ site).

  Lemma participation_ok : ⊢ participation_view state model loan.
  Proof.
    iIntros "!>" (q y s err) "[Hx [%Hsame Hview]] Hs".
    destruct Hsame as [-> ->].
    iPoseProof (gc_probe_static with "Hview") as "Hprobe".
    iApply (gc_probe_mono with "Hprobe"). iIntros (b) "[-> Hview]".
    iExists s. iSplit; first done. by iFrame.
  Qed.

  Lemma header_ok : ⊢ header_view state model loan field.
  Proof.
    iIntros "!>" (q y s after err _) "[Hx [%Hsame Hview]] (Hs & %Heq & Hlink)".
    destruct Hsame as [-> ->]. iExists k. iSplit; first done.
    iFrame "Hlink". iIntros "Hlink". by iFrame.
  Qed.

  Lemma wp_physical_api api env test as_gc :
    observation_entries field api env test as_gc -∗
    observe_api state model loan field api.
  Proof.
    iIntros "Hentries". iApply (wp_observe_api with "Hentries [] []").
    - iApply participation_ok.
    - iApply header_ok.
  Qed.

  (* The static query reads neither the GC control words nor the error
     indicator. The call can frame their actual values in the caller. *)
  Theorem wp_physical_read client api env test as_gc w :
    bit_value field k = value field w x ->
    fntbl_entry client (observe_client field api) -∗
    observation_entries field api env test as_gc -∗
    inquiry_view p t flags None -∗ bit_cell field p k -∗
    root γ x -∗ stored γ κ w -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some (bool_code (value field w x))⌝ ∗
      certificate κ field w x ∗ inquiry_view p t flags None ∗ bit_cell field p k ∗
      root γ x ∗ stored γ κ w }}.
  Proof.
    iIntros (Hbit) "Hclient Hentries Hview Hlink Hx Hs".
    iPoseProof (wp_physical_api with "Hentries") as "#Hapi".
    iPoseProof (wp_certified γ κ link_state site field client api p x
      (GCState true false w) None with "Hclient Hapi [Hx Hview] [Hs Hlink]") as "H".
    { by iFrame. }
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & [$ [_ $]] & $ & _ & $)".
  Qed.

End Read.

Section Tracking.
  Context `{!refinedcG Σ} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable x : Id.
  Variable p t : loc.
  Variable flags : Z.
  Hypothesis Hgc : have_gc flags = true.

  Lemma wp_tracked client api env test as_gc w j :
    link_number j ≠ 0 ->
    fntbl_entry client (observe_client IsTracked api) -∗
    observation_entries IsTracked api env test as_gc -∗
    inquiry_view p t flags None -∗ bit_cell IsTracked p j -∗
    root γ x -∗ stored γ κ w -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗
      inquiry_view p t flags None ∗ bit_cell IsTracked p j ∗
      root γ x ∗ stored γ κ w }}.
  Proof.
    iIntros (Hlink) "Hclient Hentries Hview Hlink Hx Hs".
    iDestruct (available with "Hs Hx") as %Hlive.
    have Heq : bit_value IsTracked j = value IsTracked w x.
    { rewrite (tracked_live _ _ Hlive). by apply bool_decide_true. }
    iPoseProof (wp_physical_read γ κ x p t flags Hgc IsTracked j _ _ _ _ _ w Heq
      with "Hclient Hentries Hview Hlink Hx Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & _ & $)".
    by rewrite (tracked_live _ _ Hlive) in Hv.
  Qed.
End Tracking.
