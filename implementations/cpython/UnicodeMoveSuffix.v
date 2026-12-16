From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import BufferStorage UnicodeUnit UnicodeClass UnicodeRecord UnicodeExtent
  UnicodePayload UCS4Span UCS4Input NativeRoom UnicodeJoinFrame UnicodeJoinMaximum UnicodeJoinSource
  UnicodeJoinText UnicodeJoinCopy UnicodeCopyViews UnicodeCopyAt UnicodeCopyUnits UnicodeCopyWriter
  UnicodeResizePrefix.

Local Open Scope Z_scope.

Section Suffix.
  Context `{!refinedcG Σ}.

  Lemma um_suffix_room r c i n :
    has_layout_loc r void* ->
    byte_block (cc_cursor r c i) (payload_bytes c (Z.of_nat n)) -∗
    native_room (cc_cursor r c i) (class_width c) n.
  Proof.
    iIntros (Hr) "Hbytes". iSplit.
    - rewrite cc_source_at. by iPureIntro; apply new_end_aligned.
    - have -> : (ly_size (it_layout (unit_type (class_width c))) * n)%nat =
        payload_bytes c (Z.of_nat n).
      { apply Nat2Z.inj. rewrite payload_length; last lia. by rewrite Nat2Z.inj_mul unit_scale. }
      done.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The left object may have moved. Only the original prefix is
     initialized. Copy at its character length, even for a wider
     destination, and recover a fully initialized compact object. *)
  Lemma wp_um_suffix u e links new r c a q y b (R : iProp Σ) :
    uj_text y b -> uj_aligned q y -> join_class c (ui_class y) = c ->
    Z.of_nat (length a + ui_count y) ≤ allocation_limit c ->
    cc_entries (uj_copy u) e links y c -∗ uj_source q y -∗
    ur_prefix token new r c (length a + ui_count y) a -∗
    (uj_source q y -∗ uj_plain token new r c (a ++ b) -∗ R) -∗
    uj_copy_at u r (length a) q (ui_count y) R.
  Proof.
    iIntros (Hy Hq Hclass Hn) "Hcode Hsource
      (%Hprefix & (Ht & Hlo & Hhi & %Hr & Hticket & Hpad) & Hrecord & Hleft & Htail) Hnext".
    destruct Hprefix as [_ Ha]. have Hd := join_width c (ui_class y). rewrite Hclass in Hd.
    have Hfit := uj_fits_pair _ _ _ _ Ha (proj1 (proj2 Hy)). rewrite Hclass in Hfit.
    have Hlen : character_count (a ++ b) = Z.of_nat (length a + ui_count y).
    { by rewrite /character_count length_app (proj1 Hy). }
    iApply (wp_uj_copy_units u e links r (length a) q y b c _ _ Hy Hq ltac:(lia) Hn
      ltac:(rewrite /ui_length; lia) with "Hcode Hsource Hrecord [Htail]").
    { have -> : length b = (length a + ui_count y - length a)%nat by rewrite (proj1 Hy); lia.
      by iApply (um_suffix_room _ _ _ _ Hr with "Htail"). }
    iIntros "Hsource Hrecord Hright". iApply ("Hnext" with "Hsource").
    rewrite /uj_plain Hlen. iSplit; first by iPureIntro; split; [apply (uj_valid c)|].
    iSplitL "Ht Hlo Hhi Hticket Hpad"; first by iFrame.
    iFrame "Hrecord". iSplit; first by iPureIntro; rewrite uj_units_size Hlen.
    iEval (rewrite cc_source_at) in "Hright". rewrite /uj_units native_split. by iFrame.
  Qed.
End Suffix.
