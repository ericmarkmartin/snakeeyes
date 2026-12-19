From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import MakeTpCallFrame MakeTpCallFinish.

Local Open Scope string_scope.

Definition mt_callback (target : addr) (p tuple : loc) : expr :=
  Call (Val (fn_loc target)) [Val p; Val tuple; Val NULL_loc].

Section Invoke.
  Context `{!refinedcG Σ}.

  Definition mt_invoke e t p tuple target (Φ : val -> iProp Σ) :=
    (WP mt_callback target p tuple {{ r,
       ⌜is_Some (val_to_loc r)⌝ ∗
       WP call_ptr (mt_leave e) t {{ _, mt_finish e t p tuple r Φ }} }})%I.

  (* No lookup occurs after building the argument tuple. The callee
     comes from the saved local, even if a callback changed the type. *)
  Lemma wps_mt_invoke e f t p tuple target Φ :
    mt_layout f -> mt_live f t p tuple -∗
    mt_call f ↦ val_of_loc (fn_loc target) -∗ mt_result f ↦ val_of_loc NULL_loc -∗
    mt_invoke e t p tuple target Φ -∗ WPs Goto "#8" {{ mt_blocks e f, mt_post f Φ }}.
  Proof.
    iIntros (Hl) "(Ht & Hp & Ha & Hk & Hy & Hd) Hfn Hr Hcall".
    pose proof Hl as (Ht & Hp & _ & _ & _ & Hr & Hf & Hy & Hd).
    mt_jump. wps_bind. iApply wp_call_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hfn"). iIntros "Hfn".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. simpl.
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr' Hleave]".
    destruct Hr' as [q Hv].
    iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ q Hv)).
    iIntros (Hresult) "Hr". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Hleave"). iIntros (ignored) "Hdrop".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (forget_pointer _ _ Hf with "Hfn") as "Hfn".
    by iApply (wps_mt_finish _ _ _ _ _ _ _ _ Hl Hv with
      "[$Ht $Hp $Ha $Hk $Hy $Hd] Hfn Hr Hdrop").
  Qed.

  Definition mt_guard e t p tuple target (Φ : val -> iProp Σ) :=
    (WP call_pair (mt_enter e) t (mt_message e) {{ v,
      ∃ n, ⌜val_to_Z v i32 = Some n⌝ ∗
        if decide (n = 0%Z) then mt_invoke e t p tuple target Φ
        else mt_finish e t p tuple (val_of_loc NULL_loc) Φ }})%I.

  (* A failed recursion guard skips both the callback and Leave.
     The tuple still has to be dropped and the error result checked. *)
  Lemma wps_mt_guard e f t p tuple target Φ :
    mt_layout f -> mt_live f t p tuple -∗
    mt_call f ↦ val_of_loc (fn_loc target) -∗ mt_result f ↦|void*| -∗
    mt_guard e t p tuple target Φ -∗ WPs Goto "#3" {{ mt_blocks e f, mt_post f Φ }}.
  Proof.
    iIntros (Hl) "(Ht & Hlive) Hfn Hr Henter".
    pose proof Hl as (Ht & _ & _ & _ & _ & _ & Hf & _).
    mt_jump. wps_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
    iIntros (Hr) "Hr". wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht". iApply @wp_value.
    iApply (wp_wand with "Henter"). iIntros (v) "H".
    iDestruct "H" as (n Hv) "Hnext". iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n = 0%Z)) as [->|Hnz].
    - rewrite (bool_decide_true (0%Z = 0%Z)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_mt_invoke _ _ _ _ _ _ _ Hl with "[$Ht $Hlive] Hfn Hr Hnext").
    - rewrite (bool_decide_false (n = 0%Z)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. mt_jump.
      iPoseProof (forget_pointer _ _ Hf with "Hfn") as "Hfn".
      by iApply (wps_mt_finish _ _ _ _ _ _ _ _ Hl (val_to_of_loc NULL_loc)
        with "[$Ht $Hlive] Hfn Hr Hnext").
  Qed.
End Invoke.
