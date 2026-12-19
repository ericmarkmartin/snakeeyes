From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import CheckCallFrame ReferenceWrappers MakeTpCallFrame.

Local Open Scope string_scope.

Section Finish.
  Context `{!refinedcG Σ}.

  (* Keep the original result, including its exact C representation,
     across a possible reentrant drop of the argument tuple. The
     function-result check observes the state after that release. *)
  Definition mt_finish e t p tuple r (Φ : val -> iProp Σ) :=
    (WP call_ptr (mt_dec e) tuple {{ _,
      WP check_call (mt_check e) t p r NULL_loc {{ Φ }} }})%I.

  Definition mt_live f t p tuple :=
    (mt_thread f ↦ val_of_loc t ∗ mt_callable f ↦ val_of_loc p ∗ mt_args_area f ∗
      mt_keywords f ↦ val_of_loc NULL_loc ∗ mt_tuple f ↦ val_of_loc tuple ∗
      mt_dict f ↦ val_of_loc NULL_loc)%I.

  Lemma wps_mt_finish e f t p tuple r q Φ :
    mt_layout f -> val_to_loc r = Some q ->
    mt_live f t p tuple -∗ mt_call f ↦|void*| -∗ mt_result f ↦ r -∗
    mt_finish e t p tuple r Φ -∗ WPs Goto "#4" {{ mt_blocks e f, mt_post f Φ }}.
  Proof.
    iIntros ((Ht & Hp & _ & _ & Hk & Hr & _ & Hy & Hd) Hv)
      "(Ht & Hp & Ha & Hk & Hy & Hd) Hfn Hr Hdrop".
    mt_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_ptr_local _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdrop"). iIntros (ignored) "Hcheck".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_reference_test _ _ _ (val_to_of_loc NULL_loc) with "[]").
    { iApply wp_if_precond_null. }
    rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    mt_jump. mt_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr". iApply @wp_value.
    iApply (wp_wand with "Hcheck"). iIntros (v) "Hout". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    iPoseProof (forget_pointer _ _ Hy with "Hy") as "Hy".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr". by iFrame.
  Qed.
End Finish.
