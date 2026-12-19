From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUTF8EqualCode UnicodeEqualFrame UnicodeEqualEncoding
  UnicodeEqualMatch UnicodeEqualRange UnicodeEqualByte UnicodeEqualChain UnicodeEqualBlocks
  UnicodeEqualAdvance.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Piece.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition ue_item f q β bs i ch :=
    ue_operands (f "s") (f "ends") (f "ch") q β bs i ch.

  (* A mismatch returns immediately. A successful comparison moves
     the byte cursor by the width selected for this code point. *)
  Lemma wps_ue_piece e a b c f q β bs i ch Φ :
    codepoint ch -> ue_range bs i ->
    fntbl_entry (ue_surrogate e) impl_Py_UNICODE_IS_SURROGATE -∗ ue_item f q β bs i ch -∗
    (if ue_failure (ue_form ch) ch (ue_rest bs i) then
       (ue_item f q β bs i ch -∗ Φ (i2v 0 i32))%I
     else
       (ue_item f q β bs (i + ue_count (ue_form ch)) ch -∗
          WPs Goto "#7" {{ ue_blocks e a b c f, Φ }})%I) -∗
    WPs Goto (ue_check_at (ue_form ch)) {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hch Hr) "Hfn Hitem Hnext".
    iPoseProof (read_ue_tests _ (f "s") (f "ends") (f "ch") q β _ _ _
      (proj1 Hch) Hr with "Hfn") as "#Htest".
    iApply wps_goto; first apply ue_check_lookup. iNext.
    rewrite /ue_check_block. wps_bind. iApply ("Htest" with "Hitem"). iIntros (v Hv) "Hitem".
    destruct (ue_failure _ _ _) eqn:Hfailure.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply wps_goto; first apply ue_failure_lookup. iNext. iApply wps_return.
      by iApply "Hnext".
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct "Hitem" as "[Hch Hspan]".
      iApply (wps_ue_advance with "Hspan").
      { apply ue_match_space in Hfailure. rewrite /ue_rest length_drop length_fmap in Hfailure.
        destruct Hr as [[_ Hi] _]. lia. }
      iIntros "Hspan". by iApply ("Hnext" with "[$Hch $Hspan]").
  Qed.
End Piece.
