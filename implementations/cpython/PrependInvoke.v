From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack PointerArray.
From SnakeEyes.CPython Require Import VectorDispatchFrame PrependFrame PrependCount
  PrependCopy PrependArray PrependRelease.

Local Open Scope Z_scope.

Definition pp_expr e f :=
  (Call (Val (pp_invoke e)) [!{PtrOp} (Val (pp_thread f));
    !{PtrOp} (Val (pp_callable f)); !{PtrOp} (Val (pp_stack f));
    UnOp (CastOp (IntOp u64)) (IntOp i64) (pp_total (pp_count f));
    !{PtrOp} (Val (pp_keywords f))])%E.

Section Invoke.
  Context `{!refinedcG Σ}.

  (* The tuple's storage is restored before the call. The vector is
     provided temporarily, even on an exception. No distinctness
     assumptions are made about the pointed-to objects. *)
  Definition pp_target e t p x a k q xs (Φ : val -> iProp Σ) :=
    (∀ stack u, ⌜val_to_Z u u64 = Some (Z.of_nat (length xs) + 1)%Z⌝ -∗
      pp_tuple a q xs -∗ pointer_array stack 1 (x :: xs) -∗
      WP vector_invoke (pp_invoke e) t p stack u k {{ r,
         ⌜is_Some (val_to_loc r)⌝ ∗ pointer_array stack 1 (x :: xs) ∗ Φ r }})%I.

  Definition pp_finish e f s (storage : iProp Σ) (Φ Ψ : val -> iProp Σ) :=
    (∀ r, storage -∗ Φ r -∗ pp_release e f s (Ψ r))%I.

  Definition pp_saved f t p a k :=
    (pp_thread f ↦ val_of_loc t ∗ pp_callable f ↦ val_of_loc p ∗
     pp_self f ↦|void*| ∗ pp_args f ↦ val_of_loc a ∗ pp_keywords f ↦ val_of_loc k)%I.

  Lemma wps_pp_invoke e f t p x a k q xs s v storage Φ Ψ :
    pp_layout f -> val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    Z.of_nat (length xs) < max_int i64 ->
    pp_saved f t p a k -∗ pp_result f ↦|void*| -∗ pp_stack f ↦ val_of_loc s -∗
    pp_count f ↦ v -∗ pp_tuple a q xs -∗ pp_vector s x xs storage -∗
    pp_target e t p x a k q xs Φ -∗ pp_finish e f s storage Φ Ψ -∗
    WPs (Val (pp_result f) <-{PtrOp} pp_expr e f; pp_release_test f)%E
      {{ pp_blocks e f, pp_post f Ψ }}.
  Proof.
    iIntros (Hl Hv Hcount) "(Ht & Hp & Hx & Ha & Hk) Hr Hs Hn Htuple [Hargs Hclose]
      Hcall Hend".
    pose proof Hl as (Ht & Hp & _ & Ha & Hk & _ & Hn & _ & Hs).
    rewrite /pp_expr. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_pp_nargs _ _ _ _ Hn Hv ltac:(lia) with "Hn"). iIntros (u Hu) "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
    iApply (wp_wand with "(Hcall [] Htuple Hargs)"); first done.
    iIntros (r) "(%Hptr & Hargs & Hout)".
    iPoseProof ("Hclose" with "Hargs") as "Hspace".
    iPoseProof ("Hend" $! r with "Hspace Hout") as "Hrelease".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ Hptr).
    iIntros (_) "Hr".
    by iApply (wps_pp_release _ _ _ _ _ Hl Hptr with
      "[$Ht $Hp $Hx $Ha $Hk] Hr Hn Hs Hrelease").
  Qed.
End Invoke.
