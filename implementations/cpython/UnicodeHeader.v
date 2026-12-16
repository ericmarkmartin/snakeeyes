From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import UnicodeState UnicodeFlags UnicodeInline UnicodeData CharKind.

Local Open Scope Z_scope.

Section Header.
  Context `{!refinedcG Σ}.

  (* Reuse the same physical state byte for the kind, compact and ASCII
     tests. Neither the interning bits nor the static allocation bit are
     constrained by a read of these three fields. *)
  Definition compact_header p kind ascii :=
    (∃ n, ⌜kind_bits n = kind ∧ flag_bit n 5 = 1 ∧ flag_bit n 6 = bool_to_Z ascii⌝ ∗
      state_byte p n)%I.

  Lemma compact_header_from_byte p interned kind ascii static :
    0 ≤ interned < 4 -> 0 ≤ kind < 8 ->
    state_byte p (state_code interned kind true ascii static) -∗
    compact_header p kind ascii.
  Proof.
    iIntros (Hi Hk) "Hstate". iExists _. iFrame "Hstate".
    iPureIntro. exact (proj2 (state_fields _ _ _ _ _ Hi Hk)).
  Qed.

  Lemma compact_kind_loan p kind ascii :
    compact_header p kind ascii -∗ unicode_kind p kind ∗
      (unicode_kind p kind -∗ compact_header p kind ascii).
  Proof.
    iIntros "(%n & %H & Hstate)". destruct H as [<- Hflags].
    iDestruct (state_kind_loan with "Hstate") as "[$ Hclose]".
    iIntros "Hkind". iExists n. iSplit; first done. by iApply "Hclose".
  Qed.

  Theorem wp_unicode_inline api e p kind ascii :
    data_entries api e (CompactData ascii) -∗ compact_header p kind ascii -∗
    loc_in_bounds (inline_data p ascii) 0 -∗
    WP call_ptr api p {{ v,
      ⌜v = val_of_loc (inline_data p ascii)⌝ ∗ compact_header p kind ascii }}.
  Proof.
    iIntros "Hentries (%n & %H & Hstate) #Hbound". destruct H as [Hkind [Hcompact Hascii]].
    iAssert (data_fields p n (CompactData ascii)) as "Hfields".
    { rewrite /data_fields. by iFrame "Hbound". }
    iPoseProof (wp_PyUnicode_DATA with "Hentries Hstate Hfields") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[$ [Hstate _]]". iExists n. by iFrame.
  Qed.
End Header.
