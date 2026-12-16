From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIStorage CompactASCII UnicodeClass UnicodeData
  UnicodeUnit UnicodeRecord UnicodeInline UnicodeRows UnicodeState UnicodeAllocatedRows
  UnicodeReadHit UTF8ViewFlags UTF8ViewRead UTF8ViewWarm UCS4ASCII UCS4Header ASCIIConsumer.

Local Open Scope Z_scope.

Lemma terminated_scan bytes :
  terminated bytes = scan_bytes bytes ++ i2v 0 u8.
Proof.
  rewrite /terminated fmap_app /scan_bytes. f_equal.
  have Hbyte : byte_val byte0 = 0 by done.
  by rewrite -{1}Hbyte octet_encoded.
Qed.

Lemma inline_terminator p bytes :
  new_end p CompactASCII (character_count (byte_val <$> bytes)) =
    inline_data p true +ₗ Z.of_nat (length (scan_bytes bytes)).
Proof.
  rewrite new_end_offset inline_address /scan_bytes /character_count !length_fmap shift_loc_assoc.
  change (p +ₗ (40 + 1 * Z.of_nat (length bytes)) = p +ₗ (40 + Z.of_nat (length bytes))).
  by rewrite Z.mul_1_l.
Qed.

Section Inline.
  Context `{!refinedcG Σ}.

  (* The ordinary data pointer and the UTF-8 pointer coincide here.
     No cache fields at offsets 40 and 48 may be read on this path. *)
  Theorem inline_view_kept p s :
    ascii_result_row p s -∗ view_kept p (inline_data p true) s (ascii_result_row p s).
  Proof.
    iIntros "([Hloc Hlength] & (%bytes & %Hbytes & Hbytes) & [%Hend Hzero])".
    iDestruct "Hloc" as (state Hkind) "(Hstate & %Hcompact & %Hascii & #Hbounds)".
    iDestruct (state_byte_share with "Hstate") as "[Hstate Hsave]".
    have Hinline := utf8_inline_state _ true true Hascii Hcompact.
    iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hlo _].
    change (1 ≤ (inline_data p true).2) in Hlo.
    subst s. iExists bytes, 1%Qp. iSplit.
    { iPureIntro. split; first lia. split; first done. by apply Qp.le_lteq; right. }
    iSplitL "Hstate Hlength".
    { iExists state. rewrite Hinline /view_route /=. by iFrame "∗ Hbounds". }
    rewrite terminated_scan heap_mapsto_app inline_terminator.
    iSplitL "Hbytes Hzero"; first by iFrame.
    iIntros "(%other & Hother & Hroute) [Hbytes Hzero]".
    iDestruct (state_byte_agree with "Hsave Hother") as %<-.
    rewrite Hinline /view_route /=.
    iDestruct "Hroute" as "(_ & _ & Hlength)".
    iSplitL "Hother Hlength".
    { iFrame "Hlength". iExists state. iFrame "Hother". iSplit; first done.
      rewrite /data_fields. by iFrame "Hbounds". }
    iSplitL "Hbytes"; first by iExists bytes; iFrame.
    rewrite inline_terminator. iFrame. iPureIntro. by rewrite -inline_terminator.
  Qed.
End Inline.
