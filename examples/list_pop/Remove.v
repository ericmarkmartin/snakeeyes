From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed Unary Slices.
From SnakeEyes.Examples.ListPop Require Import Calls Control.

Local Open Scope string_scope.
Section Remove.
  Context `{!refinedcG Σ}.
  Variable get splice size dec : loc.
  Variable a b c d : loc.
  Variable Φ : val -> iProp Σ.
  Local Notation blocks := (pop_blocks get splice size dec a b c d).
  Local Notation finish := (pop_stack a b c d Φ).

  (* Block 3 runs with one temporary reference. Only the error path
     drops it. On success the caller receives this very reference. *)
  Lemma wps_remove p q iv i :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    has_layout_loc c void* -> val_to_Z iv ssize_t = Some i -> (i+1)%Z ∈ ssize_t ->
    a ↦ val_of_loc p -∗ b ↦ iv -∗ c ↦ val_of_loc q -∗ d ↦|it_layout ssize_t| -∗
    (∀ j, ⌜val_to_Z j ssize_t = Some (i+1)%Z⌝ -∗
      WP Call (Val splice) (Val <$> slice_set_args p iv j NULL_loc) {{ after_splice dec Φ q }}) -∗
    WPs Goto "#3" {{ blocks, finish }}.
  Proof.
    iIntros (Ha Hb Hc Hi Hbound) "Ha Hb Hc Hd Hcall".
    iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_local_stop _ _ _ _ Hb Hi Hbound with "Hb"). iIntros (j Hj) "Hb".
    iApply @wp_value. simpl.
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iPoseProof ("Hcall" $! j with "[//]") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[[%Hv Hdone]|[%Hv Hdrop]]".
    - iApply wps_if; first exact Hv. simpl.
      do 2 (iApply wps_goto; [rewrite /pop_blocks lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply wps_return. iFrame "Ha Hb Hd Hdone". by iApply (forget_pointer with "Hc").
    - iApply wps_if; first exact Hv. simpl.
      iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_wand with "Hdrop"). iIntros (u) "Hdone".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_return. iFrame "Ha Hb Hd Hdone". by iApply (forget_pointer with "Hc").
  Qed.
End Remove.
