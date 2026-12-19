From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeRecord UnicodeUnit UnicodeExtent UnicodeData
  UnicodeCells UnicodeCellsRaw UnicodeModifiable UnicodeWriteFrame UnicodeWriteGuard
  UnicodeWriteSlot UnicodeMutable UnicodeJoinSource UnicodeJoinProbe UnicodeLocalRead UnicodeFetch
  UnicodeEqualStart.
Require SnakeEyes.CPython.UnicodeReadCode.

Local Open Scope Z_scope.

(* Capturing a private row preserves its exact bytes. The shape and
   all accessor choices are independent of the byte provenance. *)
Definition private_input c (s : text) raw :=
  UJInput (length s) c (class_state c) (CompactData (class_ascii c)) 1 raw.

Lemma private_input_shape c s raw :
  Z.of_nat (length raw) = class_kind c * character_count s ->
  ui_shape (private_input c s raw).
Proof.
  intros Hraw. have [_ [Ha Hk]] := new_write_class c.
  split; first done. split; first done.
  apply Nat2Z.inj. rewrite payload_length; [done|apply Nat2Z.is_nonneg].
Qed.

Lemma private_input_layout c s raw :
  class_ascii c = false -> ue_layout_matches (private_input c s raw) s.
Proof. intros Ha. split; first done. simpl. congruence. Qed.

Lemma private_start p c : new_end p c (Z.of_nat 0) = new_start p c.
Proof. by rewrite /new_end unit_offset Nat2Z.inj_0 Z.mul_0_r shift_loc_0. Qed.

Section Mutable.
  Context `{!refinedcG Σ}.

  Lemma mutable_source p t c flags s :
    mutable_text p t c flags (map Some s) -∗
    ∃ raw, uj_source p (private_input c s raw) ∗ readable_units p c 0 s raw ∗
      (uj_source p (private_input c s raw) -∗ mutable_text p t c flags (map Some s)).
  Proof.
    iIntros "(%Hflags & ((Hlo & Hhi & Hhash & Hstate & Htype) & Hflags & Hlen) & #Hstart & Hcells)".
    iEval (rewrite big_sepL_fmap) in "Hcells".
    iDestruct (pack_initialized_units p c 0 s with "[] Hcells") as
      (raw Hsize) "(Hraw & #Hread & Hback)"; first by rewrite private_start.
    iEval (rewrite private_start) in "Hraw". iEval (rewrite length_map) in "Hlen".
    iExists raw. iSplitL "Hlen Hstate Hraw".
    - iSplit; first by iPureIntro; apply private_input_shape.
      iFrame "Hlen Hstate Hraw". have [Hcompact [Hascii Hkind]] := new_write_class c.
      rewrite /data_fields /=. by iFrame "Hstart".
    - iFrame "Hread". iIntros "(_ & Hlen & Hstate & _ & Hraw)".
      rewrite /mutable_text /write_header /modify_fields length_map /unicode_cells big_sepL_fmap.
      iFrame "Hlo Hhi Hhash Hstate Htype Hflags Hlen Hstart". iSplit; first done.
      iApply "Hback". by rewrite private_start.
  Qed.

  Lemma read_private_units api p c s raw :
    fntbl_entry api UnicodeReadCode.impl_PyUnicode_READ -∗
    readable_units p c 0 s raw -∗
    unicode_indexed api p (private_input c s raw) s (uj_source p (private_input c s raw)).
  Proof.
    iIntros "#Hfn #Hread !>" (kv iv i ch Hk Hi Hpos Hlookup).
    iIntros "!>" (Φ) "(%Hshape & Hlen & Hstate & Hpath & Hraw) Hnext".
    iPoseProof ("Hread" $! (Z.to_nat i) ch with "[]") as "Hloan"; first done.
    iEval (rewrite private_start Nat.add_0_l Z2Nat.id //) in "Hloan".
    iPoseProof (wp_PyUnicode_READ_from _ _ (class_width c) (new_start p c) _ _ _ _
      Hk Hi with "Hfn Hloan Hraw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hraw]".
    iApply ("Hnext" with "[] [Hlen Hstate Hpath Hraw]"); first done. by iFrame.
  Qed.
End Mutable.
