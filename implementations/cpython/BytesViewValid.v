From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringBuffers.
From SnakeEyes.CAPI Require Import Stack Branch Unary Ternary StringBuffers.
From SnakeEyes.CPython Require Import Fields SequenceCheck ReserveCells Payload UnicodeSized
  BytePrefix CStringLength BytesViewCode BytesViewFrame BytesViewGuard BytesViewCheck
  BytesViewStore BytesViewLength BytesViewRequired BytesViewNul.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bytes_length_out (saved : option val) (n : Z) := if available saved then Some n else None.

Section Valid.
  Context `{!refinedcG Σ}.
  Implicit Types (P S : iProp Σ) (Φ : val -> iProp Σ).

  Definition bytes_validate e (saved : option val) bs Φ :=
    (if negb (available saved) && bytes_nul bs
     then WP text_set (bv_set e) (bv_value_exc e) (bv_nul e) {{ _, Φ (i2v (-1) i32) }}
     else Φ (i2v 0 i32))%I.

  Lemma wps_bytes_validate e a b c p s len saved q bs S Φ :
    (p +ₗ 32).2 ≠ 0 ->
    fntbl_entry (bv_length e) (impl_PyBytes_GET_SIZE (bv_size e)) -∗
    reads_size S (call_ptr (bv_size e) p) (Z.of_nat (length bs)) -∗
    (if available saved then emp else strlen_bytes (bv_strlen e)) -∗
    pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
    pointer_word s (p +ₗ 32) -∗ size_out len saved None -∗
    (p +ₗ 32) ↦{q} terminated bs -∗ S -∗
    (pointer_word s (p +ₗ 32) -∗ size_out len saved (bytes_length_out saved (Z.of_nat (length bs))) -∗
      (p +ₗ 32) ↦{q} terminated bs -∗ S -∗ bytes_validate e saved bs Φ) -∗
    WPs Goto (bytes_length_branch saved) {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}.
  Proof.
    iIntros (Hnz) "Hcache Hsize Hstrlen Ha Hb Hc Hptr Hout Hbytes HS Hnext".
    destruct saved as [saved|].
    - iApply (wps_bytes_counted with "Hcache Hsize Ha Hb Hc Hout HS").
      iIntros "Hout HS". by iApply ("Hnext" with "Hptr Hout Hbytes HS").
    - bytes_view_jump. wps_bind.
      iApply (wp_bytes_compare _ _ _ _ _ _ _ _ _ Hnz
        with "Hstrlen Hcache Hsize Ha Hb Hptr Hbytes HS").
      iIntros "Ha Hb Hptr Hbytes HS".
      iPoseProof ("Hnext" with "Hptr Hout Hbytes HS") as "Hresult".
      iApply wps_if; first apply i2v_bool_Some.
      rewrite /bytes_validate. destruct (bytes_nul bs).
      + bytes_view_jump. wps_bind. iApply (wp_wand with "Hresult"). iIntros (v) "Hfailed".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        by iApply (wps_bytes_failed with "Ha Hb Hc Hfailed").
      + bytes_view_jump. by iApply (wps_bytes_ok with "Ha Hb Hc Hresult").
  Qed.

  Theorem wp_PyBytes_AsStringAndSize_known e api p s len old saved t flags q bs P S Φ :
    bytes_flag flags = true -> (p +ₗ 32).2 ≠ 0 ->
    fntbl_entry api (bytes_status_body e) -∗
    fntbl_entry (bv_feature e) impl_PyType_HasFeature -∗
    fntbl_entry (bv_start e) impl_PyBytes_AS_STRING -∗
    fntbl_entry (bv_length e) (impl_PyBytes_GET_SIZE (bv_size e)) -∗
    reads_ptr P (call_ptr (bv_type e) p) t -∗
    reads_size S (call_ptr (bv_size e) p) (Z.of_nat (length bs)) -∗
    (if available saved then emp else strlen_bytes (bv_strlen e)) -∗
    P -∗ type_flags t flags -∗ loc_in_bounds p 40 -∗ S -∗
    (p +ₗ 32) ↦{q} terminated bs -∗ pointer_out s (Some old) None -∗ size_out len saved None -∗
    (P -∗ type_flags t flags -∗ S -∗ (p +ₗ 32) ↦{q} terminated bs -∗
      pointer_out s (Some old) (Some (val_of_loc (p +ₗ 32))) -∗
      size_out len saved (bytes_length_out saved (Z.of_nat (length bs))) -∗
      bytes_validate e saved bs Φ) -∗
    WP call_three api p (val_of_loc s) len {{ Φ }}.
  Proof.
    iIntros (Hflag Hnz) "Hfn Hfeature Hstart Hcache Hget Hsize Hstrlen HP Hflags Hbound
      HS Hbytes Hslot Hout Hnext".
    iApply (wp_bytes_checked with "Hfn Hfeature Hget HP Hflags Hslot"). rewrite Hflag.
    iIntros (a b c) "Ha Hb Hc HP Hflags Hslot".
    iApply (wps_bytes_store with "Hstart Hbound Ha Hb Hc Hslot Hout").
    iIntros "Ha Hb Hc Hptr Hout".
    iApply (wps_bytes_validate _ _ _ _ _ _ _ _ _ _ _ _ Hnz
      with "Hcache Hsize Hstrlen Ha Hb Hc Hptr Hout Hbytes HS").
    iIntros "Hptr Hout Hbytes HS". iApply ("Hnext" with "HP Hflags HS Hbytes [Hptr] Hout").
    by iApply bytes_pointer_out.
  Qed.
End Valid.
