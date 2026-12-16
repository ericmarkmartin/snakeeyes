From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ReserveFields IntegerCell UCS4Widen
  TruthOps UnicodeUnit UnicodeRecord UnicodeJoinProbe UnicodeMoveFrame UnicodeMoveCode
  UnicodeWriteZero.
Require SnakeEyes.CPython.UnicodeWriteCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition um_length_code (a b : loc) tail :=
  ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{struct_unicode_ascii} "length"
     <-{IntOp i64} use{IntOp i64} (Val b); tail)%E.

Definition um_zero_code e kind data (b : loc) tail :=
  (expr: Call (Val (um_write e)) [@{expr}
      UnOp (CastOp (IntOp i32)) (IntOp i32) kind;
      UnOp (CastOp PtrOp) PtrOp data; use{IntOp i64} (Val b);
      UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 0 i32)];
   tail)%E.

Section Store.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* Both the compact and indirect workers set the new length before
     calling PyUnicode_WRITE for the terminator. *)
  Lemma wps_um_length a b p n tail Q Ψ :
    pointer_word a p -∗ integer_field b i64 n -∗ loc_in_bounds p 40 -∗
    (p +ₗ 16) ↦|it_layout i64| -∗
    (pointer_word a p -∗ integer_field b i64 n -∗ integer_field (p +ₗ 16) i64 n -∗
      WPs tail {{ Q, Ψ }}) -∗ WPs um_length_code a b tail {{ Q, Ψ }}.
  Proof.
    iIntros "Ha Hb #Hbound Hl Hnext".
    iPoseProof (read_cursor a p) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iPoseProof (read_embedded _ _ p struct_unicode_ascii "length" ltac:(by eexists)
      with "Hbound Hcast") as "#Hmember".
    rewrite /um_length_code. wps_bind. iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    wps_bind. iApply ("Hmember" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hl"). iIntros "Hl".
    by iApply ("Hnext" with "Ha Hb Hl").
  Qed.

  Lemma wps_um_zero e kind data b P base width n tail Q Ψ :
    uj_value P kind i32 (unit_kind width) -∗ reads_ptr P data base -∗
    fntbl_entry (um_write e) UnicodeWriteCode.impl_PyUnicode_WRITE -∗ P -∗
    integer_field b i64 n -∗ unit_address base width n ↦|it_layout (unit_type width)| -∗
    (P -∗ integer_field b i64 n -∗ canonical_zero (unit_address base width n) width -∗
      WPs tail {{ Q, Ψ }}) -∗ WPs um_zero_code e kind data b tail {{ Q, Ψ }}.
  Proof.
    iIntros "#Hkind #Hdata Hwrite HP Hn Hcell Hnext". rewrite /um_zero_code.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply ("Hkind" with "HP"). iIntros (kv Hkv) "HP".
    iApply (wp_integer_cast _ _ _ _ _ Hkv); first exact (val_to_Z_in_range _ _ _ Hkv).
    iIntros (v Hv). iApply wp_operand. iApply ("Hdata" with "HP"). iIntros "HP".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_read_integer with "Hn"). iIntros (iv Hi) "Hn".
    iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iPoseProof (wp_PyUnicode_WRITE_zero _ _ _ _ _ _ Hv Hi with "Hwrite Hcell") as "Hstore".
    iApply (wp_wand with "Hstore"). iIntros (r) "Hz".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "HP Hn Hz").
  Qed.
End Store.
