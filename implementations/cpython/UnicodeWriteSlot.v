From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeWriteCode UnicodeCharCode UnicodeClass UnicodeUnit
  UnicodeRecord UnicodeState UnicodeFlags UnicodeData UnicodeWriteFrame UnicodeWriteUnit
  UnicodeMaximum CharKind IntegerCell TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition write_class n c :=
  flag_bit n 5 = 1 ∧ flag_bit n 6 = bool_to_Z (class_ascii c) ∧ kind_bits n = class_kind c.

Lemma new_write_class c : write_class (class_state c) c.
Proof. by destruct c. Qed.

Section Store.
  Context `{!refinedcG Σ}.

  Definition write_stores e links c :=
    (fntbl_entry (wr_kind e) impl_snakeeyes_unicode_kind ∗
      data_entries (wr_data e) links (CompactData (class_ascii c)) ∗
      fntbl_entry (wr_unit e) impl_PyUnicode_WRITE)%I.

  Definition writable_cell p c i :=
    (loc_in_bounds (new_start p c) 0 ∗
      new_end p c i ↦|it_layout (unit_type (class_width c))|)%I.

  Definition written_cell p c i ch :=
    (loc_in_bounds (new_start p c) 0 ∗
      integer_field (new_end p c i) (unit_type (class_width c)) ch)%I.

  (* The two accessor calls in the argument list read the same byte.
     The proof follows Caesium's evaluation order and restores that
     byte after each call. The only payload access is the final store. *)
  Lemma wps_write_unit e links c a j x p n iv cv i ch (Φ : val -> iProp Σ) :
    write_layout a j x -> val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    write_class n c -> ch ≤ class_limit c ->
    write_args a j x p iv cv -∗ write_stores e links c -∗
    state_byte p n -∗ writable_cell p c i -∗
    (state_byte p n -∗ written_cell p c i ch -∗ Φ (i2v 0 i32)) -∗
    WPs Goto "#4" {{ write_blocks e a j x, write_post a j x p iv cv Φ }}.
  Proof.
    iIntros ([Ha [Hj Hx]] Hi Hch [Hcompact [Hascii Hkind]] Hmax)
      "(Ha & Hj & Hx & _) (Hkind & Hdata & Hwrite) Hstate [#Hbound Hcell] Hnext".
    have Hfit : ch ∈ unit_type (class_width c).
    { apply class_fits. split; [exact (proj1 (val_to_Z_in_range _ _ _ Hch))|done]. }
    write_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_kind_state with "Hkind Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (kv) "[%Hkv Hstate]".
    iApply (wp_integer_cast _ _ _ _ _ Hkv); first exact (val_to_Z_in_range _ _ _ Hkv).
    iIntros (k Hk). rewrite Hkind in Hk.
    iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_DATA with "Hdata Hstate []") as "Hrun".
    { rewrite /data_fields. by iFrame "Hbound". }
    iApply (wp_wand with "Hrun"). iIntros (d) "(-> & Hstate & _)".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_int_local _ _ _ _ _ Hj Hi with "Hj"). iIntros "Hj".
    iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hx Hch with "Hx"). iIntros "Hx".
    iApply (wp_integer_cast _ _ _ _ _ Hch); first exact (val_to_Z_in_range _ _ _ Hch).
    iIntros (v Hv).
    iPoseProof (wp_PyUnicode_WRITE _ _ _ _ _ (class_width c) _ _ Hk Hi Hv Hfit
      with "Hwrite Hcell") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "Hcell".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iSplitL "Ha Hj Hx"; first by iFrame.
    iApply ("Hnext" with "Hstate"). by iFrame "Hbound Hcell".
  Qed.
End Store.
