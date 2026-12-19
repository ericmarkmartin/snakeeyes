From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReferenceWrappers PrependFrame.

Local Open Scope string_scope.

Definition pp_release_test f :=
  (if{IntOp i32, Some "#2"}: (use{PtrOp} (Val (pp_stack f))) !={PtrOp, PtrOp, i32}
     (AddrOf (Val (pp_small f))) then Goto "#3" else Goto "#4")%E.

Section Release.
  Context `{!refinedcG Σ}.

  Definition pp_done f :=
    (pp_thread f ↦|void*| ∗ pp_callable f ↦|void*| ∗ pp_self f ↦|void*| ∗
      pp_args f ↦|void*| ∗ pp_keywords f ↦|void*|)%I.

  (* The caller retains its local array for the final address comparison.
     Any release on the heap branch occurs before the result is reloaded. *)
  Definition pp_release e f (s : loc) (R : iProp Σ) :=
    (loc_in_bounds s 0 ∗ loc_in_bounds (pp_small f) 0 ∗
      (alloc_alive_loc s ∧ alloc_alive_loc (pp_small f) ∧
       (pp_small f ↦|mk_array_layout void* 5| ∗
        if bool_decide (s.2 ≠ (pp_small f).2)
        then WP call_ptr (pp_free e) s {{ _, R }} else R)))%I.

  Lemma pp_local e f (R : iProp Σ) :
    pp_small f ↦|mk_array_layout void* 5| -∗ R -∗ pp_release e f (pp_small f) R.
  Proof.
    iIntros "Hsmall HR". iDestruct "Hsmall" as (v Hv Hl) "Hsmall".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hsmall") as "#Hbounds".
    iFrame "Hbounds". iSplit; first by iApply (heap_mapsto_alive with "Hsmall"); rewrite Hv.
    iSplit; first by iApply (heap_mapsto_alive with "Hsmall"); rewrite Hv.
    rewrite bool_decide_false; last by intros H; apply H. iFrame "HR". iExists v. by iFrame.
  Qed.

  Lemma wps_pp_return e f r z (Φ : val -> iProp Σ) :
    pp_layout f -> val_to_loc r = Some z ->
    pp_done f -∗ pp_result f ↦ r -∗ pp_count f ↦|it_layout i64| -∗
    pp_small f ↦|mk_array_layout void* 5| -∗ pp_stack f ↦|void*| -∗ Φ r -∗
    WPs Goto "#2" {{ pp_blocks e f, pp_post f Φ }}.
  Proof.
    iIntros ((_ & _ & _ & _ & _ & Hr & _) Hz) "Hargs Hr Hn Hsmall Hs Hout".
    pp_jump. wps_bind.
    iApply (wp_reference_load _ _ _ _ Hr Hz with "Hr"). iIntros "Hr".
    iPoseProof (forget_reference _ _ _ Hr Hz with "Hr") as "Hr".
    iApply wps_return. by iFrame.
  Qed.

  Lemma wps_pp_release e f s r (Φ : val -> iProp Σ) :
    pp_layout f -> is_Some (val_to_loc r) ->
    pp_done f -∗ pp_result f ↦ r -∗ pp_count f ↦|it_layout i64| -∗
    pp_stack f ↦ val_of_loc s -∗ pp_release e f s (Φ r) -∗
    WPs pp_release_test f {{ pp_blocks e f, pp_post f Φ }}.
  Proof.
    iIntros (Hl [z Hz]) "Hargs Hr Hn Hs (#Hbase & #Hsmall & Htest)".
    pose proof Hl as (_ & _ & _ & _ & _ & _ & _ & _ & Hs).
    rewrite /pp_release_test /AddrOf. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_ptr_relop _ _ _ _ _ s (pp_small f) (bool_decide (s.2 ≠ (pp_small f).2))
      i32 with "Hbase Hsmall"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit; first by iDestruct "Htest" as "[$ _]".
    iSplit; first by iDestruct "Htest" as "[_ [$ _]]".
    iNext. iDestruct "Htest" as "[_ [_ [Hspace Hafter]]]".
    destruct (bool_decide (s.2 ≠ (pp_small f).2)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      pp_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hafter"). iIntros (v) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_pp_return _ _ _ _ _ Hl Hz with "Hargs Hr Hn Hspace Hs Hout").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      pp_jump. iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      by iApply (wps_pp_return _ _ _ _ _ Hl Hz with "Hargs Hr Hn Hspace Hs Hafter").
  Qed.
End Release.
