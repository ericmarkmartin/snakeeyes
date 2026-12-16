From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Capsules.
From SnakeEyes.Iris Require Import Contract Capsules.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Branch Reference Binding CString Capsules.
From SnakeEyes.Examples.Construction Require Import Code.
From SnakeEyes.Examples.Construction Require Export Proof.
Local Open Scope string_scope.

Section Destructor.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : capsule_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable handle : loc -> O -> iProp Σ.

  Local Lemma exact_pointer v p :
    pointer_value v (Some p) -> v = val_of_loc p.
  Proof.
    intros [Hv Hnz]. destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; done.
  Qed.

  (* Accessors preserve the callback state. Their results are raw
     addresses, so the cell and the tuple read are independent premises. *)
  Lemma wp_observer client ctx payload get old p cell x w (Q : val -> iProp Σ) :
    Capsules.contents model w old = Some (Capsule x None (Some client) (Some cell)) ->
    fntbl_entry client (impl_client_tuple_observer ctx payload get) -∗
    getter_spec model runtime handle Context ctx -∗
    get_pointer_spec model runtime handle payload -∗
    live_argument handle p (Some old) -∗ runtime w None -∗ cell ↦|void*| -∗
    (live_argument handle p (Some old) -∗ runtime w None -∗
       WP call_index get x (i2v 0 i64) {{ v, ⌜is_Some (val_to_loc v)⌝ ∗ Q v }}) -∗
    WP call_ptr client p {{ _, ∃ v, cell ↦ v ∗ Q v }}.
  Proof.
    iIntros (Hobj) "Hfn #Hctx Hptr Hp Hw Hcell Hget".
    iApply (wp_observer_calls client ctx payload get p cell x Q with "Hfn Hcell").
    iPoseProof ("Hctx" $! p (Some old) w with "Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (c) "H".
    iDestruct "H" as (r Hv after Hr) "[Hp Hw]".
    rewrite /read /view Hobj in Hr. destruct Hr as [-> ->].
    iSplit; first by iPureIntro; apply exact_pointer.
    have Hvalid : valid model w (Some old) None = true.
    { by rewrite /Capsules.valid /Capsules.find /view Hobj. }
    iPoseProof (wp_valid_pointer model runtime handle payload p NULL_loc 1
      (Some old) None w Hvalid with "Hptr Hp [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (t) "(%Ht & Hp & _ & Hw)".
    rewrite /Capsules.find /view Hobj in Ht.
    iSplit; first by iPureIntro; apply exact_pointer.
    by iApply ("Hget" with "Hp Hw").
  Qed.
End Destructor.
