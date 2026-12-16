From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields SequenceCheck SizeDispatch FieldValidity Payload
  ObjectDropType GCHeader UnicodeClass UnicodeRecord UnicodeExtent UnicodeFlags UnicodePayload
  UnicodeNewFrame UnicodeJoinFrame UnicodeJoinGuard UnicodeJoinProbe UnicodeJoinText
  UnicodeAppendTyped UnicodeMoveProbe.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Access.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma um_operand u p t flags :
    ua_type_code u -∗
    ua_operand u p (type_word p t ∗ type_flags t flags) (feature flags (1 ≪ 28)).
  Proof.
    iIntros "[Htype Hflag]". iSplit.
    - iApply (valid_inside _ (object_type p t)); last iApply ptr_field_valid.
      iIntros "!> [Ht _]". by iApply (type_word_borrow with "Ht").
    - iApply (uj_check_from with "Hflag"). by iApply wp_Py_TYPE_word.
  Qed.

  Lemma um_read_length api new p c s :
    fntbl_entry api ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    reads_size (uj_plain token new p c s) (call_ptr api p) (character_count s).
  Proof.
    iIntros "#Hcode !>" (Φ) "(%Hfit & Hticket & (#Hb & (Hlen & Hhash & Hstate) & Htail) & Hdata) Hnext".
    iAssert (loc_in_bounds p 40) as "#H40".
    { iApply (loc_in_bounds_shorten with "Hb").
      have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
      destruct (class_ascii c); lia. }
    iPoseProof (um_length_word api p (character_count s) with "Hcode") as "#Hread".
    iApply ("Hread" with "[$H40 $Hlen]"). iIntros (v Hv) "[_ Hlen]".
    by iApply ("Hnext" with "[] [$Hticket $Hb $Hlen $Hhash $Hstate $Htail $Hdata]").
  Qed.

  Lemma um_read_compact api new p c s :
    fntbl_entry api UnicodeDataCode.impl_snakeeyes_unicode_compact -∗
    uj_value (uj_plain token new p c s) (call_ptr api p) u32 1.
  Proof.
    iIntros "#Hcode !>" (Φ) "(%Hfit & Hticket & Hrecord & Hdata) Hnext".
    iPoseProof (state_access_initialized p c (character_count s)) as "#Hloan".
    iPoseProof (wp_snakeeyes_unicode_compact_from with "Hloan Hcode Hrecord") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hrecord]".
    iApply ("Hnext" with "[] [$Hticket $Hrecord $Hdata]"); by destruct c.
  Qed.
End Access.
