From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward Stack Branch.
From SnakeEyes.CPython Require Import UnicodeNewCode UnicodeClass IntegerCell ArgumentFrame TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition store_state (api p : loc) (kind ascii : val) :=
  Call (Val api) [Val p; Val kind; Val ascii].

Section StateStore.
  Context `{!refinedcG Σ}.

  (* Both masks preserve their operands on all four reachable paths. *)
  Lemma wp_shift_field k v n mask shift (Φ : val -> iProp Σ) :
    has_layout_loc k (it_layout i32) -> val_to_Z v i32 = Some n ->
    val_to_Z (i2v mask i32) i32 = Some mask ->
    val_to_Z (i2v shift i32) i32 = Some shift ->
    Z.land n mask = n -> int_arithop_sidecond i32 n shift (n ≪ shift) ShlOp ->
    k ↦ v -∗ (∀ w, ⌜val_to_Z w i32 = Some (n ≪ shift)⌝ -∗ k ↦ v -∗ Φ w) -∗
    WP (((use{IntOp i32} (Val k)) &{IntOp i32, IntOp i32} (i2v mask i32))
          <<{IntOp i32, IntOp i32} (i2v shift i32))%E {{ Φ }}.
  Proof.
    iIntros (Hk Hv Hmask Hshift Hsame Hrange) "Hk Hnext".
    iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply (wp_int_arithop _ _ _ _ n mask n); [done|done|by rewrite /int_arithop_result Hsame|done|].
    iIntros (u Hu). iNext.
    iApply (wp_int_arithop _ _ _ _ n shift (n ≪ shift)); [by eapply val_to_of_Z|done|done|done|].
    iIntros (w Hw). iNext. iApply ("Hnext" with "[] Hk"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Theorem wp_snakeeyes_unicode_store api p kv av c :
    val_to_Z kv i32 = Some (class_kind c) ->
    val_to_Z av i32 = Some (bool_to_Z (class_ascii c)) ->
    fntbl_entry api impl_snakeeyes_unicode_store -∗ (p +ₗ 32) ↦|it_layout u8| -∗
    WP store_state api p kv av {{ _, integer_field (p +ₗ 32) u8 (class_state c) }}.
  Proof.
    iIntros (Hkv Hav) "#Hfn Hstate".
    iAssert (loc_in_bounds (p +ₗ 32) 0) as "#Hbound".
    { iDestruct "Hstate" as (v) "(_ & _ & Hstate)". by iApply (heap_mapsto_loc_in_bounds_0 with "Hstate"). }
    iApply (wp_argument_frame [("unicode", PtrOp); ("kind", IntOp i32); ("is_ascii", IntOp i32)]
      _ api [val_of_loc p; kv; av] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Hu & Hk & Ha & _)".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_operand. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_shift_field _ _ _ _ _ _ Harg0 Hkv with "Hk"); [done|done|by destruct c|by destruct c|].
    iIntros (uk Huk) "Hk".
    iApply (wp_int_arithop _ _ _ _ (class_kind c ≪ 2) 32 (Z.lor (class_kind c ≪ 2) 32));
      [done|done|done|done|].
    iIntros (w Hw). iNext. iApply wp_right_operand.
    iApply (wp_shift_field _ _ _ _ _ _ Harg1 Hav with "Ha"); [done|done|by destruct c|by destruct c|].
    iIntros (ua Hua) "Ha".
    iApply (wp_int_arithop _ _ _ _ (Z.lor (class_kind c ≪ 2) 32)
      (bool_to_Z (class_ascii c) ≪ 6) (class_state c));
      [by eapply val_to_of_Z|done|by destruct c|done|].
    iIntros (v Hv). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hv)); first by destruct c.
    iIntros (b Hb). wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Harg with "Hu"). iIntros "Hu".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_ptr_offset _ _ p _ _ 32); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_sz1. }
    iNext. rewrite offset_loc_sz1; last done.
    iApply (wps_store _ _ _ (IntOp u8) with "Hstate"); first exact (val_to_Z_length _ _ _ Hb).
    iIntros (Hbyte) "Hstate". iApply wps_return. iFrame "Hu Hk Ha".
    iSplit; first done. iExists b. by iFrame.
  Qed.
End StateStore.
