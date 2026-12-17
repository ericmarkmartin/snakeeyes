From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ByteFrame ByteLoop ASCIIMask MemCompare
  MemCompareModel MemCompareLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Entry.
  Context `{!refinedcG Σ}.

  (* One concrete implementation of the sign-only contract. The
     zero-length path does not read either address. *)
  Theorem wp_memcmp api :
    fntbl_entry api memcmp_body -∗ mem_compare api.
  Proof.
    iIntros "#Hentry !>" (p q nv α β xs ys Hlen Hn) "Hx Hy".
    iApply (wp_byte_frame memcmp_body api "a" "b" "n" "i" void* p (val_of_loc q) nv
      (Z.of_nat (length xs)) _ with "Hentry"); [done|done|apply val_of_loc_n_length|done|].
    iIntros (a b l k Ha Hb Hl) "Ha Hb Hl Hk".
    copy_jump. iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first done.
    iIntros (Hk) "Hk".
    iApply (wps_memcmp_loop a b l k p q nv _ α β xs ys (i2v 0 u64) 0 _ Ha Hb Hl Hk Hn
      ltac:(done) Hlen ltac:(lia) with "Ha Hb Hl Hk [Hx] [Hy]").
    - by rewrite /byte_address offset_loc_0.
    - by rewrite /byte_address offset_loc_0.
    - iIntros "Ha Hb Hl Hk Hx Hy". rewrite /byte_address !offset_loc_0. iFrame.
      iExists (byte_order xs ys). iPureIntro.
      by destruct (cmp_range xs ys) as [-> | [-> | ->]].
  Qed.
End Entry.
