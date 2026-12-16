From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload SequenceCheck Probe UnicodeFlags
  UnicodeNewFrame UnicodeJoinProbe UnicodeModifiable UnicodeMoveProbe UnicodeWarmFields UnicodeWarmRead.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Loan.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uw_read_length api new p c s k bytes :
    fntbl_entry api ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    reads_size (uw_text token new p c s k bytes) (call_ptr api p) (character_count s).
  Proof.
    iIntros "#Hcode !>" (Φ)
      "(%Hfit & Hticket & ((Hlen & Hflags) & Hz & [#Hb Hview] & Hcache) & Hdata) Hnext".
    iAssert (loc_in_bounds p 40) as "#H40".
    { by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    iPoseProof (um_length_word api p (character_count s) with "Hcode") as "#Hread".
    iApply ("Hread" with "[$H40 $Hlen]"). iIntros (v Hv) "[_ Hlen]".
    by iApply ("Hnext" with "[] [$Hticket $Hb $Hlen $Hflags $Hz $Hview $Hcache $Hdata]").
  Qed.

  Lemma uw_read_compact api new p c s k bytes :
    fntbl_entry api UnicodeDataCode.impl_snakeeyes_unicode_compact -∗
    uj_value (uw_text token new p c s k bytes) (call_ptr api p) u32 1.
  Proof.
    iIntros "#Hcode !>" (Φ) "(%Hfit & Hticket & Hrecord & Hdata) Hnext".
    iPoseProof (uw_state token p c (character_count s) k bytes) as "#Hloan".
    iPoseProof (wp_snakeeyes_unicode_compact_from with "Hloan Hcode Hrecord") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hrecord]".
    iApply ("Hnext" with "[] [$Hticket $Hrecord $Hdata]"); by destruct c.
  Qed.

  Lemma uw_read_private m api p new c s k bytes flags :
    nu_type new = mo_base m ->
    modify_entries m api -∗
    reads_flag (uw_text token new p c s k bytes ∗ type_flags (nu_type new) flags)
      (call_ptr api p) true.
  Proof.
    iIntros (Htype) "Hcode".
    iPoseProof (um_modify_word _ _ p c flags with "Hcode") as "#Hread".
    iApply (flag_access with "[] Hread").
    iIntros "!> [(%Ht & (Htype & Hlo & Hhi & Hticket) &
      ((Hlen & Hhash & Hstate) & Hz & [#Hb Hview] & Hcache) & Hdata) Hflags]".
    iAssert (loc_in_bounds p 40) as "#H40".
    { by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    rewrite -Htype. iSplitL "Hlo Hhi Hhash Hstate Htype Hflags"; first by iFrame "H40 ∗".
    iIntros "[(Hlo & Hhi & [_ Hhash] & Hstate & Htype) Hflags]".
    by iFrame "Hb ∗".
  Qed.
End Loan.
