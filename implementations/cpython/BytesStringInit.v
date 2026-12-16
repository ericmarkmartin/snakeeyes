From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen TruthOps
  Increment GCReference InitFrame InitVar MemCopyModel BytesNewFrame BytesNewRow
  BytesNewHash BytesNewInit BytesViewRow BytesStringFrame BytesStringCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Initialize.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  (* The prior size_t overflow guard justifies the cast in the call
     to _PyObject_InitVar and the extra byte in the final memcpy. *)
  Lemma wps_bytes_string_initialize d scan a b c src q bs p refs Φ :
    Z.of_nat (length bs) ≤ bytes_limit ->
    bytes_initializer d -∗ fntbl_entry (bn_copy d) memcpy_body -∗
    pointer_word a src -∗ integer_field b u64 (Z.of_nat (length bs)) -∗ pointer_word c p -∗
    src ↦{q} terminated bs -∗ bytes_blank token p (length bs) -∗ low_count (bn_type d) refs -∗
    tracer_disabled (bn_runtime d) -∗
    (src ↦{q} terminated bs -∗ bytes_loaded token d p bs -∗
      low_count (bn_type d) (incremented refs) -∗ tracer_disabled (bn_runtime d) -∗
      Φ (val_of_loc p)) -∗
    WPs Goto "#3" {{ bytes_string_blocks d scan a b c, bytes_string_post a b c Φ }}.
  Proof.
    iIntros (Hlimit) "[Hinit Hhash] Hcopy Ha Hb Hc Hsrc
      [(%Halign & #Hbound & Hticket) (Hblank & Hfield & Hdata & Hzero)] Htype Htrace Hnext".
    bytes_new_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor c p) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Hc"). iIntros "Hc".
    iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_read_integer with "Hb"). iIntros (u Hu) "Hb".
    have Hrange : Z.of_nat (length bs) ∈ i64.
    { change (Z.of_nat (length bs) ≤ 9223372036854775807 - 33) in Hlimit.
      change (-2^63 ≤ Z.of_nat (length bs) ≤ 2^63-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hu Hrange). iIntros (v Hv).
    iPoseProof (wp_init_worker (bn_init d) p (bn_type d) (Some (v, Z.of_nat (length bs))) refs Hv
      with "Hinit Hblank Htype Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (w) "(Hheader & Htype & Htrace)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "Hc"). iIntros "Hc".
    iApply wp_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iPoseProof (wp_set_ob_shash _ _ (i2v (-1) i64) (-1) ltac:(done)
      with "Hhash Hbound Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hfield".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_string_copy _ _ _ _ _ _ _ _ _ Hlimit
      with "Hcopy Hbound Ha Hb Hc Hsrc Hdata Hzero").
    iIntros (z) "Ha Hb Hc Hsrc Hdst".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply (wps_bytes_string_return with "Ha Hb Hc").
    iApply ("Hnext" with "Hsrc [Hticket Hheader Hfield Hdst] Htype Htrace").
    rewrite /bytes_loaded /bytes_ticket. by iFrame "∗ Hbound".
  Qed.
End Initialize.
