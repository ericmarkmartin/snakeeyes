From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask UCS4Input UCS4Widen UCS4ASCII UnicodeUnit
  UnicodeNativeRead UnicodeScanWindow.

Local Open Scope Z_scope.

Section Octet.
  Context `{!refinedcG Σ}.

  (* A successful lookup lends precisely one byte and its alignment,
     for either fixed-length data or the terminating byte of a string. *)
  Lemma byte_unit_loan q β bs i c :
    0 ≤ i -> bs !! Z.to_nat i = Some c ->
    ⊢ unit_loan (q ↦{β} scan_bytes bs) q ByteWidth i (byte_val c).
  Proof.
    intros Hi Hlookup.
    rewrite scan_encoding.
    have Hidx : (byte_val <$> bs) !! Z.to_nat i = Some (byte_val c)
      by rewrite list_lookup_fmap Hlookup.
    have Hlen : 0 < character_count (byte_val <$> bs).
    { rewrite /character_count length_fmap. apply lookup_lt_Some in Hlookup. lia. }
    have Hrange := byte_in_range c.
    have Hfit : byte_val c ∈ u8 by change (0 ≤ byte_val c ≤ 255); lia.
    iApply (unit_window_loan q ByteWidth _ _ _ _ ltac:(by apply has_layout_loc_1) Hi Hidx Hfit).
    by iApply us_window_span.
  Qed.
End Octet.
