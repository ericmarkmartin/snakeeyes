From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UnicodeData UnicodeReadHit
  UCS4Frame UCS4Room UCS4Input UCS4Widen UCS4Branch UCS4Mask UCS4Span UCS4Start
  FromWideWord FromWideScanFrame FromWideFrame FromWideLoad FromWideLimit FromWideDispatch
  FromWideBranch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_initialize e f a byte :=
  (Val (cv_out a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (fw_pointer (fw_data e) (ff_dst f));
   ucs_mirror (ff_in f) (cv_iter a)
     (Val (cv_end a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
       ((use{PtrOp} (Val (ff_in f))) at_offset{it_layout i32, PtrOp, IntOp i64}
         (use{IntOp i64} (Val (ff_size f))));
      Val (cv_count a) <-{IntOp i64} ucs_distance a LongWidth;
      Val (cv_until a) <-{PtrOp} ((use{PtrOp} (Val (cv_iter a)))
        at_offset{it_layout i32, PtrOp, IntOp u64} (unroll_expr (cv_count a)));
      Goto (fw_test byte true)))%E.

Lemma fw_init_lookup e r f byte :
  fw_blocks e r f !! fw_label (narrow_width byte) =
    Some (fw_initialize e f (fw_slots f byte) byte).
Proof. by destruct byte, r. Qed.

Section Initialize.
  Context `{!refinedcG Σ}.

  Definition fw_cursors a p d n :=
    (pointer_word (cv_iter a) p ∗ pointer_word (cv_out a) d ∗
     pointer_word (cv_end a) (ucs_advance p n) ∗
     pointer_word (cv_until a) (ucs_advance p (unrolled n)) ∗
     cv_count a ↦|it_layout i64|)%I.

  Lemma wps_fw_start e links r f byte h p path s Φ :
    let width := narrow_width byte in let a := fw_slots f byte in
    s ≠ [] -> data_entries (fw_data e) links path -∗
    fw_args f p (character_count s) -∗ pointer_word (ff_dst f) h -∗
    fw_convert a -∗ char_location h path width -∗ p ↦ units Wide s -∗
    (fw_args f p (character_count s) -∗ pointer_word (ff_dst f) h -∗
      fw_cursors a p (data_pointer h path) (length s) -∗
      char_location h path width -∗ p ↦ units Wide s -∗
      WPs Goto (fw_test byte true) {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto (fw_label width) {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    intros width a. iIntros (Hne) "Hdata [Hp Hn] Hd (Hi & Ho & He & Hz & Hcount) Hloc Hsrc Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hstart".
    iDestruct (fw_bounds _ _ _ _ (Nat.le_refl _) with "Hsrc") as "#Hend".
    iDestruct (fw_bounds _ _ _ _ (proj1 (unrolled_size _)) with "Hsrc") as "#Huntil".
    iApply (wps_goto _ _ _ _ (fw_init_lookup e r f byte)). iNext. rewrite /fw_initialize.
    wps_bind. iApply wp_operand. iApply (wp_fw_pointer with "Hdata Hd Hloc"). iIntros "Hd Hloc".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_set_word with "Ho"). iIntros "Ho".
    iApply (wps_ucs_mirror with "Hp Hi"). iIntros "Hp Hi".
    wps_bind. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (wp_ptr_offset _ _ p _ _ (character_count s) (it_layout i32) with "Hend");
      [apply val_to_of_loc|done|].
    iNext. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_set_word with "He"). iIntros "He". wps_bind.
    iApply (wp_unit_distance _ LongWidth p s _ _ (val_to_Z_in_range _ _ _ Hv)
      (fw_live_next _ _ _ (fw_live_start p _ _ Hne)) with "Hstart Hend Hi He Hsrc").
    iIntros (x Hx) "Hi He Hsrc".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hx with "Hcount"). iIntros "Hcount".
    wps_bind. iApply wp_left_operand.
    iApply (wp_unroll_expr _ (length s) with "Hcount"). iIntros (u Hu) "Hcount".
    iApply wp_right_operand. iApply (read_cursor with "Hi"). iIntros "Hi".
    iApply (wp_ptr_offset _ _ p _ _ (Z.of_nat (unrolled (length s))) (it_layout i32)
      with "Huntil"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_set_word with "Hz"). iIntros "Hz".
    iDestruct (forget_integer with "Hcount") as "Hcount".
    by iApply ("Hnext" with "[$Hp $Hn] Hd [$Hi $Ho $He $Hz $Hcount] Hloc Hsrc").
  Qed.
End Initialize.
