From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Ssize StringBuffers.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen Payload
  BytesViewCode BytesViewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Length.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma read_bytes_length e a p n P :
    fntbl_entry (bv_length e) (impl_PyBytes_GET_SIZE (bv_size e)) -∗
    reads_size P (call_ptr (bv_size e) p) n -∗
    reads_size (pointer_word a p ∗ P) (size_call_expr (bv_length e) a) n.
  Proof.
    iIntros "#Hcache #Hsize !>" (Φ) "[[%Ha Ha] HP] Hnext".
    iPoseProof (read_cached_from "self" with "Hsize Hcache") as "#Hget"; first discriminate.
    iPoseProof (read_size_call a _ _ _ _ Ha with "Hget") as "#Hcall".
    iApply ("Hcall" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    by iApply ("Hnext" with "[] [$Ha $HP]").
  Qed.

  Lemma wps_bytes_ok e a b c p s len Φ :
    pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗ Φ (i2v 0 i32) -∗
    WPs Goto "#3" {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}.
  Proof.
    iIntros "Ha Hb Hc Hout". bytes_view_jump. iApply wps_return.
    by iApply (bytes_status_done with "Ha Hb Hc Hout").
  Qed.

  Lemma wps_bytes_counted e a b c p s len saved n P Φ :
    fntbl_entry (bv_length e) (impl_PyBytes_GET_SIZE (bv_size e)) -∗
    reads_size P (call_ptr (bv_size e) p) n -∗
    pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
    size_out len (Some saved) None -∗ P -∗
    (size_out len (Some saved) (Some n) -∗ P -∗ Φ (i2v 0 i32)) -∗
    WPs Goto "#4" {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}.
  Proof.
    iIntros "Hcache Hsize Ha Hb Hc Hslot HP Hnext".
    iPoseProof (read_bytes_length _ a with "Hcache Hsize") as "#Hget".
    bytes_view_jump. wps_bind.
    iApply ("Hget" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    wps_bind. iApply (read_cursor with "Hc"). iIntros "Hc".
    iPoseProof (output_layout len saved None with "Hslot") as "Hslot".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hslot").
    iIntros "(%Hl & %u & %Hu & Hu)".
    iApply (wps_bytes_ok with "Ha Hb Hc"). iApply ("Hnext" with "[Hu] HP").
    iExists u. by iFrame.
  Qed.
End Length.
