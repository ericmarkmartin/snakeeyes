From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen Payload
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatSum BytesConcatFrame BytesAppendFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ip_measure e s :=
  (Call (Val (bc_size e)) [UnOp (CastOp PtrOp) PtrOp
    (use{PtrOp} (!{PtrOp} (Val (bc_left s))))])%E.
Definition ip_size s := (use{IntOp i64} (Val (bc_oldsize s)))%E.
Definition ip_limit (n m : nat) :=
  if bool_decide (Z.of_nat (n + m) > max_int i64) then "#14" else "#15".

Section Length.
  Context `{!refinedcG Σ}.
  Implicit Types (S : iProp Σ) (Φ : val -> iProp Σ) (n m : nat).

  Lemma read_ip_size s n :
    ⊢ reads_size (integer_field (bc_oldsize s) i64 (Z.of_nat n)) (ip_size s) (Z.of_nat n).
  Proof. iIntros "!>" (Φ) "Hn Hnext". by iApply (wp_read_integer with "Hn Hnext"). Qed.

  Lemma read_ip_measure e s pv p n S :
    reads_size S (call_ptr (bc_size e) p) (Z.of_nat n) -∗
    reads_size (pointer_word (bc_left s) pv ∗ pointer_word pv p ∗ S)
      (ip_measure e s) (Z.of_nat n).
  Proof.
    iIntros "#Hsize !>" (Φ) "(Ha & Hp & HS) Hnext".
    iPoseProof (read_cursor (bc_left s) pv) as "#Hpv".
    iPoseProof (read_word _ _ _ p with "Hpv") as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    rewrite /ip_measure. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "[$Ha $Hp]"). iIntros "[Ha Hp]".
    iApply ("Hsize" with "HS"). iIntros (v Hv) "HS".
    by iApply ("Hnext" with "[] [$Ha $Hp $HS]").
  Qed.

  (* The measured object is the one currently found at *pv. *)
  Lemma wps_ip_measure e s pv p n m S Φ :
    reads_size S (call_ptr (bc_size e) p) (Z.of_nat n) -∗
    ip_waiting s pv -∗ pointer_word pv p -∗ S -∗ ac_length (bc_view s) (Z.of_nat m) -∗
    (ip_saved s pv n -∗ pointer_word pv p -∗ S -∗ ac_length (bc_view s) (Z.of_nat m) -∗
      WPs Goto (ip_limit n m) {{ bc_blocks e s, bc_post s Φ }}) -∗
    WPs Goto "#22" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Hsize [(Ha & Hb & Ht) Hn] Hp HS Hm Hnext".
    iPoseProof (read_ip_measure _ s pv with "Hsize") as "#Hread".
    bc_jump. bc_jump. wps_bind.
    iApply ("Hread" with "[$Ha $Hp $HS]"). iIntros (v Hv) "(Ha & Hp & HS)".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hn"). iIntros "Hn". wps_bind.
    iApply (wp_ac_overflow_from (ip_size s) with "[] Hn Hm"); first iApply read_ip_size.
    iIntros "Hn Hm". iApply wps_if; first apply i2v_bool_Some.
    rewrite /ip_limit. destruct (bool_decide (Z.of_nat (n + m) > max_int i64));
      by iApply ("Hnext" with "[$Ha $Hb $Ht $Hn] Hp HS Hm").
  Qed.

  Lemma wps_ip_overflow e s pv n Φ :
    ip_saved s pv n -∗
    WP Call (Val (ac_oom (bc_buffers e))) [] {{ _, ip_error e (bc_view s) pv Φ }} -∗
    WPs Goto "#14" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Hs Hoom". bc_jump. wps_bind.
    iApply (wp_wand with "Hoom"). iIntros (v) "Herror".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply (wps_ip_error with "Hs Herror").
  Qed.
End Length.
