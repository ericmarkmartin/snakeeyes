From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  Increment GCReference InitFrame InitVar BytesNewCode BytesNewFrame BytesNewRow BytesNewHash.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Initialize.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bytes_initializer e :=
    (init_entries (bn_init e) (Some (i2v 0 i64, 0)) ∗
      fntbl_entry (bn_hash e) impl_set_ob_shash)%I.

  (* Install the count, type, length, uncached hash and sentinel in
     the fresh block. This path is called with use_calloc == 0. *)
  Lemma wps_bytes_initialize e a b c p n refs Φ :
    bytes_initializer e -∗ integer_field a i64 (Z.of_nat n) -∗ integer_field b i32 0 -∗
    pointer_word c p -∗ bytes_blank token p n -∗ low_count (bn_type e) refs -∗
    tracer_disabled (bn_runtime e) -∗
    (bytes_private token e p n -∗ low_count (bn_type e) (incremented refs) -∗
      tracer_disabled (bn_runtime e) -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#9" {{ bytes_size_blocks e a b c, bytes_size_post a b c Φ }}.
  Proof.
    iIntros "[Hinit Hhash] Ha Hb Hc
      [(%Halign & #Hbound & Hticket) (Hblank & Hfield & Hdata & Hzero)] Htype Htrace Hnext".
    bytes_new_jump. bytes_new_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor c p) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Hc"). iIntros "Hc".
    iApply @wp_value. simpl.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iPoseProof (wp_init_worker (bn_init e) p (bn_type e) (Some (v, Z.of_nat n)) refs Hv
      with "Hinit Hblank Htype Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "(Hheader & Htype & Htrace)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "Hc"). iIntros "Hc".
    iApply wp_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iPoseProof (wp_set_ob_shash _ _ (i2v (-1) i64) (-1) ltac:(done)
      with "Hhash Hbound Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hfield".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_right_operand.
    iApply (wp_read_integer with "Hb"). iIntros (f Hf) "Hb".
    iApply (wp_int_eq _ _ _ 0 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. bytes_new_jump.
    iApply (wps_bytes_end with "Hbound Hc Ha Hzero"). iIntros "Hc Ha Hzero".
    bytes_new_jump. wps_bind. iApply ("Hcast" with "Hc"). iIntros "Hc".
    iApply wps_return.
    iPoseProof (forget_integer with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb".
    iPoseProof (forget_word with "Hc") as "Hc".
    rewrite /bytes_size_post. iFrame "Ha Hb Hc".
    iApply ("Hnext" with "[Hticket Hheader Hfield Hdata Hzero] Htype Htrace").
    rewrite /bytes_private /bytes_record /bytes_ticket. by iFrame "∗ Hbound".
  Qed.
End Initialize.
