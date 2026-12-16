From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields SequenceCheck Payload ReserveCells
  IntegerCell TruthOps UnicodeState CharKind UnicodeUnit UCS4Widen WideCharCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma wide_char_layout :
  ly_size struct_wide_ascii = 40%nat ∧
  offset_of (sl_members struct_wide_ascii) "length" = Some 16%nat ∧
  offset_of (sl_members struct_wide_ascii) "state" = Some 32%nat.
Proof. done. Qed.

(* A comparison to sizeof(wchar_t) tests for kind 4. The projected
   branch uses the raw masked byte to preserve the native code. *)
Lemma wchar_kind_bits n : Z.land n 28 = 4 * kind_bits n.
Proof.
  change 28 with (Z.land (Z.ones 5) (Z.lnot (Z.ones 2))).
  rewrite Z.land_assoc Z.land_ones; last done.
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  rewrite /kind_bits Z.shiftr_div_pow2; last done.
  change 7 with (Z.ones 3). rewrite Z.land_ones; last done.
  change (n mod 32 - (n mod 32) mod 4 = 4 * (n / 4 mod 8)). lia.
Qed.

Definition wchar_mask (a : loc) :=
  (UnOp (CastOp (IntOp i32)) (IntOp u8)
    (use{IntOp u8} (UnOp (CastOp PtrOp) PtrOp
      (&((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{struct_wide_ascii} "state"))))
   &{IntOp i32, IntOp i32} (i2v 28 i32))%E.

Section Header.
  Context `{!refinedcG Σ}.

  Lemma read_widechar_size api p n :
    fntbl_entry api impl_unicode_get_widechar_size -∗
    reads_size (unicode_length p n) (call_ptr api p) n.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hlen Hnext".
    iApply (wp_one_local_layout (it_layout i64) "unicode" "res" with "Hfn"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". iApply wps_goto; first done. iNext.
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local _ p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hread".
    iApply (read_int_field _ _ _ struct_wide_ascii "length" i64 n _ ltac:(by eexists)
      with "Hread Ha Hlen"). iIntros (v Hv) "Ha Hlen".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hm"). iIntros "Hm".
    wps_bind. iApply (wp_read_integer with "Hm"). iIntros (u Hu) "Hm".
    iApply wps_return. iDestruct (forget_integer with "Hm") as "Hm".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame.
    by iApply ("Hnext" with "[] Hlen").
  Qed.

  Lemma wp_wchar_mask a p n (Φ : val -> iProp Σ) :
    loc_in_bounds p 40 -∗ pointer_word a p -∗ state_byte p n -∗
    (∀ v, ⌜val_to_Z v i32 = Some (4 * kind_bits n)%Z⌝ -∗
      pointer_word a p -∗ state_byte p n -∗ Φ v) -∗
    WP wchar_mask a {{ Φ }}.
  Proof.
    iIntros "#Hb Ha (%q & %v & %Hv & Hv) Hnext".
    rewrite /wchar_mask /AddrOf. iApply wp_left_operand. iApply wp_operand.
    wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    wp_bind. iApply (wp_get_member _ _ p struct_wide_ascii "state" with "Hb"); [apply val_to_of_loc|by eexists|]. iNext.
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_deref with "Hv"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|
      exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hv". rewrite (mem_cast_id_int _ _ _ Hv).
    have Hrange := val_to_Z_in_range _ _ _ Hv. change (0 ≤ n ≤ 255) in Hrange.
    iApply (wp_integer_cast _ _ _ _ _ Hv); first by change (-2147483648 ≤ n ≤ 2147483647); lia.
    iIntros (u Hu). iApply (wp_int_arithop _ _ _ _ n 28 (Z.land n 28)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] Ha [Hv]").
    - iPureIntro. rewrite -wchar_kind_bits. by eapply val_to_of_Z.
    - iExists q, v. by iFrame.
  Qed.
End Header.
