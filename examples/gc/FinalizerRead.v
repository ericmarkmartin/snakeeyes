From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Finalizers FinalizerRead.
From SnakeEyes.Iris Require Import Ownership Finalizers FinalizerRead.
From SnakeEyes.CAPI Require Import Status Unary GC.
From SnakeEyes.Examples.GC Require Import Proof.

(* The read client borrows a counted caller root. A positive
   IsFinalized result supplies persistent evidence in this registry.
   A negative result describes only the current world. *)
Section Read.
  Context `{!refinedcG Σ} {E : Type}
    `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable extra : gc_state (finalizer_world Id) -> option E -> iProp Σ.
  Variable loan : loc -> Id -> iProp Σ.
  Local Notation state := (runtime γ κ extra).
  Definition borrowed (p : loc) x := (root γ x ∗ loan p x)%I.

  Theorem wp_certified field client api p x s err :
    fntbl_entry client (observe_client field api) -∗
    observe_api state model borrowed field api -∗
    borrowed p x -∗ state s err -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some (bool_code (value field (payload s) x))⌝ ∗
      certificate κ field (payload s) x ∗ borrowed p x ∗ state s err }}.
  Proof.
    iIntros "Hfn Hapi Hp Hs".
    iPoseProof (wp_observation with "Hfn Hapi") as "#Hclient".
    iPoseProof (wp_observe_known state model borrowed field client p x s err true
      (gc_header (payload s) x) ltac:(done) eq_refl with "Hclient Hp Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & [Hx Hp] & Hstore & Hr)".
    iDestruct (certify_read γ κ field (payload s) x with "Hstore Hx") as "#H".
    iSplit; first done. iFrame "H". by iFrame.
  Qed.

  (* Another callback may have changed the graph since the first read.
     Only the persistent mark and a live root have to survive. *)
  Theorem wp_still_finalized client api p x s err :
    fntbl_entry client (observe_client IsFinalized api) -∗
    observe_api state model borrowed IsFinalized api -∗
    Finalizers.finalized κ x -∗ borrowed p x -∗ state s err -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some 1 ∧ ¬armed (payload s) x⌝ ∗
      borrowed p x ∗ state s err }}.
  Proof.
    iIntros "Hfn Hapi #Hdone Hp Hs".
    iPoseProof (wp_certified with "Hfn Hapi Hp Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & _ & [Hx Hp] & Hstore & Hr)".
    iDestruct (stable γ κ (payload s) x with "Hstore Hx Hdone") as %[Hval Honce].
    rewrite Hval in Hv. iSplit; first done. by iFrame.
  Qed.
End Read.
