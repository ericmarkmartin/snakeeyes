From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen SequenceCheck
  ReferenceWrappers ReserveFields BytesViewCode BytesViewFrame BytesViewGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Pointer.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wp_bytes_address a p Φ :
    loc_in_bounds p 40 -∗ pointer_word a p -∗
    (pointer_word a p -∗ Φ (val_of_loc (p +ₗ 32))) -∗
    WP ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{struct_bytesobject} "ob_sval")%E {{ Φ }}.
  Proof.
    iIntros "#Hb Ha Hnext". iPoseProof (read_cursor a p) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_embedded _ _ _ struct_bytesobject "ob_sval" ltac:(by eexists)
      with "Hb Hcast") as "#Hread".
    by iApply ("Hread" with "Ha Hnext").
  Qed.

  Theorem wp_PyBytes_AsString e api p t flags P Φ :
    fntbl_entry api (bytes_pointer_body e) -∗
    fntbl_entry (bv_feature e) impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (bv_type e) p) t -∗ P -∗ type_flags t flags -∗
    (if bytes_flag flags
     then loc_in_bounds p 40 ∗ (P -∗ type_flags t flags -∗ Φ (val_of_loc (p +ₗ 32)))
     else type_flags t flags -∗ bytes_named_error e t P (Φ (val_of_loc NULL_loc))) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hfeature #Hget HP Hflags Hnext".
    iApply (wp_reference_frame _ _ "op" _ p with "Hfn"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha". bytes_view_jump.
    iApply (wps_bytes_guard with "Hfeature Hget [$Ha] HP Hflags"); first done.
    iIntros "Ha HP Hflags". destruct (bytes_flag flags).
    - iDestruct "Hnext" as "[Hbound Hnext]". bytes_view_jump. bytes_view_jump. wps_bind.
      iApply (wp_bytes_address with "Hbound Ha"). iIntros "Ha".
      iApply wps_return. iSplitL "Ha"; first by iApply forget_word.
      by iApply ("Hnext" with "HP Hflags").
    - bytes_view_jump. wps_bind.
      iPoseProof (wp_bytes_named_error with "Hget Ha HP (Hnext Hflags)") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[Ha Hout]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. iFrame "Hout". by iApply forget_word.
  Qed.
End Pointer.
