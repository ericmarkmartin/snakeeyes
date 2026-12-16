From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen UCS4Start
  PayloadCall UnicodeClass UnicodeUnit UnicodeRecord UnicodeJoinProbe UnicodeAppendWidths
  UnicodeMoveFrame UnicodeMoveGuard UnicodeMoveStore.
Require SnakeEyes.CPython.UnicodeWriteCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Restore.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  Definition um_initialize e p R := (WP call_ptr (um_init e) p {{ _, R }})%I.

  Definition um_record e p c n R :=
    (∃ P, uj_value P (call_ptr (um_kind e) p) i32 (class_kind c) ∗
      reads_ptr P (call_ptr (um_data e) p) (new_start p c) ∗ P ∗
      fntbl_entry (um_write e) UnicodeWriteCode.impl_PyUnicode_WRITE ∗
      loc_in_bounds p 40 ∗ (p +ₗ 16) ↦|it_layout i64| ∗
      new_end p c n ↦|it_layout (unit_type (class_width c))| ∗
      (P -∗ integer_field (p +ₗ 16) i64 n -∗ canonical_zero (new_end p c n) (class_width c) -∗ R))%I.

  Lemma wps_um_init e a p R tail Q Ψ :
    pointer_word a p -∗ um_initialize e p R -∗
    (pointer_word a p -∗ R -∗ WPs tail {{ Q, Ψ }}) -∗
    WPs (expr: Call (Val (um_init e)) [@{expr} use{PtrOp} (Val a)]; tail) {{ Q, Ψ }}.
  Proof.
    iIntros "Ha Hinit Hnext". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hinit"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Ha HR").
  Qed.

  (* Reallocation failed. CPython establishes a new reference at
     the original address before it reports the memory error. *)
  Lemma wps_um_failed e s p n Φ :
    um_saved s p n -∗ um_initialize e p (um_nomemory e (Φ (val_of_loc NULL_loc))) -∗
    WPs Goto "#9" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "([Hp Hn] & Htail) Hinit". indexed_jump.
    iApply (wps_um_init with "Hp Hinit"). iIntros "Hp Herr".
    wps_bind. iApply (wp_wand with "Herr"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    by iApply (um_finish _ p n with "[$Hp $Hn $Htail] Hout").
  Qed.

  (* Only the local pointer is assigned here. The caller's
     PyObject ** still contains the old pointer during creation. *)
  Lemma wps_um_restored e s p n r c Φ :
    um_args s p n -∗ um_sizes s -∗
    um_trace s ↦|void*| -∗ um_hook_data s ↦|void*| -∗ um_copy s ↦|void*| -∗
    pointer_word (um_fresh s) r -∗
    um_initialize e r (um_record e r c n (Φ (val_of_loc r))) -∗
    WPs Goto "#8" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "[Hp Hn] Hsz Ht Hd Hc Hr Hinit". indexed_jump.
    wps_bind. iApply (read_cursor with "Hr"). iIntros "Hr".
    iDestruct (forget_word with "Hp") as "Hp". iDestruct (forget_word with "Hr") as "Hr".
    iApply (wps_set_word with "Hp"). iIntros "Hp".
    iApply (wps_um_init with "Hp Hinit").
    iIntros "Hp (%P & #Hkind & #Hdata & HP & Hwrite & #Hbound & Hlen & Hcell & Hnext)".
    iApply (wps_um_length with "Hp Hn Hbound Hlen"). iIntros "Hp Hn Hlen".
    iPoseProof (ua_local _ (um_p s) with "Hkind") as "#Hk".
    iPoseProof (read_payload_word (um_p s) with "Hdata") as "#Hbase".
    iApply (wps_um_zero _ _ _ _ _ _ (class_width c) with "Hk Hbase Hwrite [$Hp $HP] Hn Hcell").
    iIntros "[Hp HP] Hn Hzero". wps_bind.
    iApply (read_cursor with "Hp"). iIntros "Hp". iApply wps_return.
    by iApply (um_finish _ r n with "[$Hp $Hn $Ht $Hd $Hc $Hr $Hsz] (Hnext HP Hlen Hzero)").
  Qed.
End Restore.
