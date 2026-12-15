From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch TypeChecks TruthOps TruthDispatch GCTrackCode GCLinks.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Caesium rejects the source's (uintptr_t)-1. The specialized helper
   uses the value of the complete constant expression under C unsigned
   modular arithmetic on this target. *)
Lemma gc_mask_cast : val_of_Z (-1) u64 None = None.
Proof. done. Qed.

Lemma gc_mask_constant :
  Z_lunot (bits_per_int u64) (((-1 mod int_modulus u64) ≪ 2) mod int_modulus u64) = 3.
Proof. done. Qed.

Section SetLinks.
  Context `{!refinedcG Σ}.

  Lemma wp__PyGCHead_SET_NEXT api h dest old R :
    fntbl_entry api impl__PyGCHead_SET_NEXT -∗ valid_pointer R dest -∗
    link_cell h NextLink old -∗ R -∗
    WP call_pair api h dest {{ _, link_cell h NextLink (Pointer dest) ∗ R }}.
  Proof.
    iIntros "Hapi Hvalid Hcell HR".
    iApply (wp_type_pair_named "gc" "next" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_link_value with "Hvalid HR"). iIntros (v Hv) "HR".
    iApply (wps_write_link _ _ _ _ NextLink _ _ _ _ Ha Hv with "Ha Hcell").
    iIntros "Ha Hcell". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  Definition previous_bits old (dest : loc) := Z.lor (Z.land (link_number old) 3) dest.2.

  Lemma wp_gc_set_prev api h dest old R :
    fntbl_entry api impl_snakeeyes_gc_set_prev -∗ valid_pointer R dest -∗
    link_cell h PreviousLink old -∗ R -∗
    WP call_pair api h dest {{ _, link_cell h PreviousLink (Numeric (previous_bits old dest)) ∗ R }}.
  Proof.
    iIntros "Hapi Hvalid Hcell HR".
    iApply (wp_call (val_of_loc api) [val_of_loc h;val_of_loc dest] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Htmp _]".
      iExists (λ _, (a ↦|void*| ∗ b ↦|void*| ∗ tmp ↦|it_layout u64| ∗
        link_cell h PreviousLink (Numeric (previous_bits old dest)) ∗ R)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & Htmp & Hpost)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_link_value with "Hvalid HR"). iIntros (u [Hu _]) "HR".
      iApply (wps_store _ _ _ (IntOp u64) with "Htmp"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Htmp) "Htmp". wps_bind. iApply wp_left_operand. iApply wp_left_operand.
      iApply (wp_read_link _ _ PreviousLink _ _ Ha with "Ha Hcell").
      iIntros (v [Hv _]) "Ha Hcell".
      iApply (wp_int_arithop _ _ _ _ (link_number old) 3 (Z.land (link_number old) 3));
        [done|done|done|done|].
      iIntros (r Hr). iNext. iApply wp_right_operand.
      iApply (wp_int_local _ _ _ _ _ Htmp Hu with "Htmp"). iIntros "Htmp".
      iApply (wp_int_arithop _ _ _ _ (Z.land (link_number old) 3) dest.2 (previous_bits old dest));
        [by eapply val_to_of_Z|done|done|done|].
      iIntros (result Hresult). iNext.
      have Hlink : link_value (Numeric (previous_bits old dest)) result.
      { split; [by eapply val_to_of_Z|done]. }
      iApply (wps_write_link _ _ _ _ PreviousLink _ _ _ _ Ha Hlink with "Ha Hcell").
      iIntros "Ha Hcell". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Htmp Hu with "Htmp") as "Htmp". by iFrame.
  Qed.
End SetLinks.
