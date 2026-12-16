From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen Probe UnicodeClass
  UnicodeAppendWidths UnicodeMoveFrame UnicodeMoveGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition um_flush_code e (a : loc) tail :=
  (expr: Call (Val (um_free e))
     [@{expr} Call (Val (um_cache e)) [@{expr} use{PtrOp} (Val a)]];
   expr: Call (Val (um_set_length e)) [@{expr} use{PtrOp} (Val a);
     UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32)];
   expr: Call (Val (um_set e)) [@{expr} use{PtrOp} (Val a); NULL];
   tail)%E.

Section Cache.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  (* Releasing a separate UTF-8 allocation can invalidate the old
     view even if the following reallocation fails. *)
  Definition um_flush e p R :=
    (WP call_ptr (um_cache e) p {{ v, WP Call (Val (um_free e)) [Val v] {{ _,
       WP call_index (um_set_length e) p (i2v 0 i64) {{ _,
       WP call_pair (um_set e) p NULL_loc {{ _, R }} }} }} }})%I.

  Definition um_purge e p R :=
    (∃ P separate, reads_flag P (call_ptr (um_has e) p) separate ∗ P ∗
      (P -∗ if separate then um_flush e p R else R))%I.

  Lemma wps_um_flush e a p R tail Q Ψ :
    pointer_word a p -∗ um_flush e p R -∗
    (pointer_word a p -∗ R -∗ WPs tail {{ Q, Ψ }}) -∗
    WPs um_flush_code e a tail {{ Q, Ψ }}.
  Proof.
    iIntros "Ha Hflush Hnext". rewrite /um_flush_code.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hflush"). iIntros (v) "Hfree".
    iApply (wp_wand with "Hfree"). iIntros (z) "Hset".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_wand with "Hset"). iIntros (u) "Hptr".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply @wp_value. simpl. iApply (wp_wand with "Hptr"). iIntros (w) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Ha HR").
  Qed.

  Lemma wps_um_purge e s p n c R Φ :
    0 < n -> n ≤ allocation_limit c ->
    um_measured s p n c -∗ um_purge e p R -∗
    (um_sized s p n (allocation_size c n) -∗ R -∗
      WPs Goto "#4" {{ um_blocks e s, um_post s Φ }}) -∗
    WPs Goto "#3" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros (Hn Hfit) "Hs (%P & %sep & #Hcheck & HP & Hfinish) Hnext".
    indexed_jump. iApply (wps_um_bytes _ _ _ _ _ _ _ Hn Hfit with "Hs").
    iIntros "([Hp Hn] & Htail)".
    iPoseProof (ua_local _ (um_p s) p P i32 (bool_to_Z sep) with "Hcheck") as "#Hlocal".
    wps_bind. iApply ("Hlocal" with "[$Hp $HP]"). iIntros (v Hv) "[Hp HP]".
    iSpecialize ("Hfinish" with "HP"). iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct sep; indexed_jump.
    - iApply (wps_um_flush e with "Hp Hfinish"). iIntros "Hp HR".
      by iApply ("Hnext" with "[$Hp $Hn $Htail] HR").
    - by iApply ("Hnext" with "[$Hp $Hn $Htail] Hfinish").
  Qed.
End Cache.
