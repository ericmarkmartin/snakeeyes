From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import BufferMethods MakeTpCallFrame MakeTpCallFinish
  MakeTpCallInvoke.

Local Open Scope string_scope.

Section Prepare.
  Context `{!refinedcG Σ}.

  (* Positional calls short-circuit before consulting the type of any
     keyword object or building a temporary keyword dictionary. *)
  Lemma wps_mt_positional e f t p tuple target Φ :
    mt_layout f -> mt_thread f ↦ val_of_loc t -∗ mt_callable f ↦ val_of_loc p -∗
    mt_args_area f -∗ mt_keywords f ↦ val_of_loc NULL_loc -∗
    mt_call f ↦ val_of_loc (fn_loc target) -∗ mt_tuple f ↦ val_of_loc tuple -∗
    mt_dict f ↦|void*| -∗ mt_result f ↦|void*| -∗
    mt_guard e t p tuple target Φ -∗ WPs Goto "#2" {{ mt_blocks e f, mt_post f Φ }}.
  Proof.
    iIntros (Hl) "Ht Hp Ha Hk Hfn Hy Hd Hr Hguard".
    pose proof Hl as (_ & _ & _ & _ & Hk & _).
    mt_jump. wps_bind. rewrite /LogicalOr. wp_bind.
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk". wp_bind.
    iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
    rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
    iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    mt_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd".
    by iApply (wps_mt_guard _ _ _ _ _ _ _ Hl with
      "[$Ht $Hp $Ha $Hk $Hy $Hd] Hfn Hr Hguard").
  Qed.

  Definition mt_array_call (api a : loc) (n : val) : expr :=
    Call (Val api) [Val a; Val n].

  Definition mt_build e t p a n target (Φ : val -> iProp Σ) :=
    (WP mt_array_call (mt_from_array e) a n {{ v,
       ∃ tuple, ⌜v = val_of_loc tuple⌝ ∗ wp_if_precond tuple ∗
         if decide (tuple = NULL_loc) then Φ (val_of_loc NULL_loc)
         else mt_guard e t p tuple target Φ }})%I.

  (* The function pointer is already saved. Failure to package the
     arguments returns immediately and does not enter recursion. *)
  Lemma wps_mt_build e f t p a n count target Φ :
    mt_layout f -> val_to_Z n i64 = Some count ->
    mt_thread f ↦ val_of_loc t -∗ mt_callable f ↦ val_of_loc p -∗
    mt_args f ↦ val_of_loc a -∗ mt_count f ↦ n -∗ mt_keywords f ↦ val_of_loc NULL_loc -∗
    mt_call f ↦ val_of_loc (fn_loc target) -∗
    mt_tuple f ↦|void*| -∗ mt_dict f ↦|void*| -∗ mt_result f ↦|void*| -∗
    mt_build e t p a n target Φ -∗ WPs Goto "#1" {{ mt_blocks e f, mt_post f Φ }}.
  Proof.
    iIntros (Hl Hv) "Ht Hp Ha Hn Hk Hfn Hy Hd Hr Hbuild".
    pose proof Hl as (Ht & Hp & Ha & Hn & Hk & _ & Hf & _).
    mt_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
    iApply (wp_wand with "Hbuild"). iIntros (v) "H".
    iDestruct "H" as (tuple ->) "[Htest Hnext]".
    iApply (wps_store _ _ _ PtrOp with "Hy"); first apply val_of_loc_n_length.
    iIntros (Hy) "Hy". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply (wp_pointer_null with "Htest").
    destruct (decide (tuple = NULL_loc)) as [->|Hlive].
    - rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      mt_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
      iPoseProof (forget_pointer _ _ Hf with "Hfn") as "Hfn".
      iPoseProof (forget_pointer _ _ Hy with "Hy") as "Hy". by iFrame.
    - rewrite (bool_decide_false (tuple = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. mt_jump.
      by iApply (wps_mt_positional _ _ _ _ _ _ _ Hl with
        "Ht Hp [$Ha $Hn] Hk Hfn Hy Hd Hr Hnext").
  Qed.
End Prepare.
