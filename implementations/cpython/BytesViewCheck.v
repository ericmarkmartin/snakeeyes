From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Ternary StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells SequenceCheck BytesViewCode
  BytesViewFrame BytesViewGuard BytesViewRequired.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wp_bytes_checked e api p s len old t flags P Φ :
    fntbl_entry api (bytes_status_body e) -∗
    fntbl_entry (bv_feature e) impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (bv_type e) p) t -∗ P -∗ type_flags t flags -∗
    pointer_out s (Some old) None -∗
    (if bytes_flag flags
     then ∀ a b c, pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
       P -∗ type_flags t flags -∗ pointer_out s (Some old) None -∗
       WPs Goto "#2" {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}
     else type_flags t flags -∗ pointer_out s (Some old) None -∗
       bytes_named_error e t P (Φ (i2v (-1) i32))) -∗
    WP call_three api p (val_of_loc s) len {{ Φ }}.
  Proof.
    iIntros "Hfn Hfeature #Hget HP Hflags Hslot Hnext".
    iApply (wp_bytes_required with "Hfn Hslot"). iIntros (a b c) "Ha Hb Hc Hslot".
    bytes_view_jump. iApply (wps_bytes_guard with "Hfeature Hget Ha HP Hflags").
    iIntros "Ha HP Hflags". destruct (bytes_flag flags).
    - bytes_view_jump. by iApply ("Hnext" with "Ha Hb Hc HP Hflags Hslot").
    - bytes_view_jump. wps_bind.
      iPoseProof (wp_bytes_named_error with "Hget Ha HP (Hnext Hflags Hslot)") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[Ha Hout]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_bytes_failed with "Ha Hb Hc Hout").
  Qed.
End Check.
