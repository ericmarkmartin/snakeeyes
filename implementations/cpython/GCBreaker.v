From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields SequenceCheck GCScheduleCode.

Local Open Scope string_scope.

Lemma breaker_layout :
  ly_size struct__ts = 312%nat /\
  offset_of (sl_members struct__ts) "eval_breaker" = Some 24%nat.
Proof. done. Qed.

Definition eval_breaker t := t at{struct__ts}ₗ "eval_breaker".
Definition has_bit bits mask := bool_decide (Z.land bits mask ≠ 0).

Section Breaker.
  Context `{!refinedcG Σ}.

  Lemma read_eval_breaker a t :
    has_layout_loc a void* -> loc_in_bounds t (ly_size struct__ts) -∗
    reads_ptr (a ↦ val_of_loc t) (&((!{PtrOp} (Val a)) at{struct__ts} "eval_breaker"))%E
      (eval_breaker t).
  Proof.
    intros Ha. iIntros "#Ht !>" (Φ) "Ha HΦ".
    rewrite /AddrOf. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct__ts "eval_breaker" with "Ht");
      [apply val_to_of_loc|by eexists|]. iNext. by iApply "HΦ".
  Qed.

  Lemma wp__Py_set_eval_breaker_bit api atomic t bit mask (P : iProp Σ) :
    val_to_Z bit u64 = Some mask ->
    fntbl_entry api (impl__Py_set_eval_breaker_bit atomic) -∗
    loc_in_bounds t (ly_size struct__ts) -∗
    WP Call (Val atomic) [Val (eval_breaker t);Val bit] {{ _, P }} -∗
    WP Call (Val api) [Val t;Val bit] {{ _, P }}.
  Proof.
    iIntros (Hbit) "Hapi #Ht Hatomic". have Hlen := val_to_Z_length _ _ _ Hbit.
    iApply (wp_call (val_of_loc api) [val_of_loc t;bit] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ _, (a ↦|void*| ∗ b ↦|it_layout u64| ∗ P)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & HP)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_eval_breaker _ _ Ha with "Ht") as "#Hread".
      iApply ("Hread" with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hb Hbit with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hatomic"). iIntros (r) "HP".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hbit with "Hb") as "Hb". by iFrame.
  Qed.

  Definition breaker_read (K : Z -> iProp Σ) (v : val) : iProp Σ :=
    (∃ bits, ⌜val_to_Z v u64 = Some bits⌝ ∗ K bits)%I.

  Definition breaker_result (K : Z -> iProp Σ) mask (r : val) : iProp Σ :=
    (∃ bits, ⌜val_to_Z r i32 = Some (bool_to_Z (has_bit bits mask))⌝ ∗ K bits)%I.

  Lemma wp__Py_eval_breaker_bit_is_set api atomic t bit mask K :
    val_to_Z bit u64 = Some mask ->
    fntbl_entry api (impl__Py_eval_breaker_bit_is_set atomic) -∗
    loc_in_bounds t (ly_size struct__ts) -∗
    WP call_ptr atomic (eval_breaker t) {{ breaker_read K }} -∗
    WP Call (Val api) [Val t;Val bit] {{ breaker_result K mask }}.
  Proof.
    iIntros (Hbit) "Hapi #Ht Hatomic". have Hlen := val_to_Z_length _ _ _ Hbit.
    iApply (wp_call (val_of_loc api) [val_of_loc t;bit] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlocal.
      destruct locals as [|m [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hm _]".
      iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout u64| ∗ m ↦|it_layout u64| ∗ breaker_result K mask r)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & Hm & HP)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_eval_breaker _ _ Ha with "Ht") as "#Hread".
      iApply ("Hread" with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hatomic"). iIntros (v) "Hresult".
      iDestruct "Hresult" as (bits Hv) "HK".
      iApply (wps_store _ _ _ (IntOp u64) with "Hm"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
      iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hbit with "Hb"). iIntros "Hb".
      iApply (wp_int_arithop _ _ _ _ bits mask (Z.land bits mask)); [done|done|done|done|].
      iIntros (r Hr). iNext. iApply wp_right_operand.
      iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
      iApply (wp_int_ne _ _ _ (Z.land bits mask) 0); [by eapply val_to_of_Z|done|]. iNext.
      iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hbit with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iFrame "Ha Hb Hm". iExists bits. iFrame. iPureIntro. eapply val_to_of_Z. apply val_of_Z_bool.
  Qed.
End Breaker.
