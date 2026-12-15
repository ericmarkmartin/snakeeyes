From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps TypeChecks TruthDispatch
  GCLinks GCSetLinks GCTrackFrame GCUnlinkCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* The specializations keep integer pointer provenance only when
   neither of the two back-link flags is set. *)
Definition plain_word k := Z.land (link_number k) 3 = 0.

Lemma plain_next_address p :
  has_layout_loc (link_address p NextLink) (it_layout u64) -> plain_word (Pointer p).
Proof.
  rewrite /has_layout_loc /aligned_to caesium_config.enforce_alignment_value.
  change ((8 | p.2 + 0) -> Z.land p.2 (Z.ones 2) = 0).
  intros [k Hk]. rewrite Z.land_ones; last done.
  replace p.2 with ((k * 2) * 4) by lia. by rewrite Z.mod_mul.
Qed.

Lemma plain_store k q :
  plain_word k -> previous_bits k q = q.2.
Proof. intros H. rewrite /previous_bits H. done. Qed.

Lemma plain_load k :
  plain_word k -> link_number k ∈ u64 ->
  Z.land (link_number k) (((-1 mod int_modulus u64) ≪ 2) mod int_modulus u64) = link_number k.
Proof.
  intros Hplain Hrange.
  change (Z.land (link_number k) (Z.land (Z.ones 64) (Z.lnot 3)) = link_number k).
  rewrite Z.land_assoc Z.land_ones; last done.
  rewrite Z.mod_small; last (change (0 ≤ link_number k ≤ 2^64 - 1) in Hrange; lia).
  have H := Z.land_lor_distr_r (link_number k) 3 (Z.lnot 3).
  rewrite Z.lor_lnot_diag Z.land_m1_r Hplain Z.lor_0_l in H. done.
Qed.

Definition plain_get d := if d is NextLink then impl__PyGCHead_NEXT else impl_snakeeyes_gc_plain_prev.

Lemma plain_layout :
  struct_gc_head = GCTrackCode.struct_gc_head /\
  impl__Py_AS_GC = GCTrackCode.impl__Py_AS_GC /\
  impl__PyGCHead_SET_NEXT = GCTrackCode.impl__PyGCHead_SET_NEXT /\
  impl__PyGCHead_SET_PREV = GCTrackCode.impl__PyGCHead_SET_PREV.
Proof. split; first by apply struct_layout_eq. done. Qed.

Section Plain.
  Context `{!refinedcG Σ}.

  Definition read_number d k :=
    if d is NextLink then link_number k
    else Z.land (link_number k) (((-1 mod int_modulus u64) ≪ 2) mod int_modulus u64).

  Lemma wp_plain_get d api h dest R :
    (d = PreviousLink -> plain_word (Pointer dest)) ->
    fntbl_entry api (plain_get d) -∗ valid_pointer R dest -∗
    link_cell h d (Pointer dest) -∗ R -∗
    WP call_ptr api h {{ v, ⌜v = val_of_loc dest ∧ read_number d (Pointer dest) = dest.2⌝ ∗
      link_cell h d (Pointer dest) ∗ R }}.
  Proof.
    iIntros (Hplain) "Hfn #Hvalid Hcell HR".
    iApply (wp_one_local_layout (it_layout u64) "gc" (if d is NextLink then "next" else "prev")
      with "Hfn"); [by destruct d|by destruct d|by destruct d|].
    iIntros (a b Ha) "Ha Hb".
    destruct d; iApply wps_goto; try by rewrite /local_blocks lookup_fmap /=.
    all: iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind.
    1: iApply (wp_read_link _ _ NextLink _ _ Ha with "Ha Hcell").
    2: iApply (wp_read_link _ _ PreviousLink _ _ Ha with "Ha Hcell").
    all: iIntros (v Hv) "Ha Hcell";
      iApply (wps_store _ _ _ (IntOp u64) with "Hb"); first exact (val_to_Z_length _ _ _ (proj1 Hv)).
    all: iIntros (Hb) "Hb"; wps_bind; iApply wp_operand;
      iApply (wp_int_local _ _ _ _ _ Hb (proj1 Hv) with "Hb"); iIntros "Hb";
      iApply (wp_link_pointer _ _ _ _ Hv with "Hvalid HR"); iIntros "HR"; iApply wps_return;
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha";
      iPoseProof (forget_int _ _ _ _ Hb (proj1 Hv) with "Hb") as "Hb";
      iFrame; iPureIntro; split; try done.
    by apply (plain_load (Pointer dest) (Hplain eq_refl) (val_to_Z_in_range _ _ _ (proj1 Hv))).
  Qed.

  Lemma wp_plain_set api h dest old R :
    plain_word old ->
    fntbl_entry api impl_snakeeyes_gc_plain_set_prev -∗ valid_pointer R dest -∗
    link_cell h PreviousLink old -∗ R -∗
    WP call_pair api h dest {{ _, ⌜previous_bits old dest = dest.2⌝ ∗
      link_cell h PreviousLink (Pointer dest) ∗ R }}.
  Proof.
    iIntros (Hplain) "Hapi Hvalid Hcell HR".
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
        link_cell h PreviousLink (Pointer dest) ∗ R)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & Htmp & Hpost)". iFrame. iPureIntro. by apply plain_store. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_link_value with "Hvalid HR"). iIntros (u Hlink) "HR".
      have Hu := proj1 Hlink.
      iApply (wps_store _ _ _ (IntOp u64) with "Htmp"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Htmp) "Htmp". wps_bind.
      iApply (wp_int_local _ _ _ _ _ Htmp Hu with "Htmp"). iIntros "Htmp".
      iApply (wps_write_link _ _ _ _ PreviousLink _ _ _ _ Ha Hlink with "Ha Hcell").
      iIntros "Ha Hcell". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Htmp Hu with "Htmp") as "Htmp". by iFrame.
  Qed.
End Plain.
