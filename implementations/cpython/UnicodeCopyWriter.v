From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeExtent UnicodeRecord UnicodePayload
  UnicodeJoinFrame UnicodeJoinMaximum UnicodeJoinSource UnicodeJoinSources UnicodeJoinText
  UCS4Input NativeRoom FromWideRoom UnicodeCopyViews UnicodeCopyAt UnicodeCopyUnits
  UnicodeConcatReserve.

Local Open Scope Z_scope.

Lemma uj_wider x y :
  class_kind (ui_class x) ≤ class_kind (uj_class x y) ∧
  class_kind (ui_class y) ≤ class_kind (uj_class x y).
Proof. rewrite /uj_class join_width. lia. Qed.

Lemma uj_units_size c s :
  length (uj_units c s) = payload_bytes c (character_count s).
Proof.
  apply Nat2Z.inj. rewrite /uj_units native_length payload_length; first done.
  rewrite /character_count. lia.
Qed.

Section Writer.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The split point is the left character count multiplied by the
     result width. The left source can have a different byte length. *)
  Lemma uj_write_text u e links new p q x y a b :
    uj_text x a -> uj_text y b -> uj_aligned p x -> uj_aligned q y ->
    cc_entries (uj_copy u) e links x (uj_class x y) -∗
    cc_entries (uj_copy u) e links y (uj_class x y) -∗
    uj_pair_writer token u new p q x y (uj_units (uj_class x y) (a ++ b)).
  Proof.
    iIntros (Hx Hy Hp Hq) "Hfirst Hsecond".
    iIntros (r R Hfit) "[Hx Hy] (Ht & Hcount & Hhi & Hrecord & %Hr & Hticket & Hpad & Hroom) Hnext".
    have [Hn _] := uj_text_pair _ _ _ _ Hx Hy. have [Hleft Hright] := uj_wider x y.
    have Hzero : cc_cursor r (uj_class x y) 0 = new_start r (uj_class x y).
    { by rewrite cc_source_at source_at_zero. }
    have Hoffset : cc_cursor r (uj_class x y) (ui_count x) =
        source_at (new_start r (uj_class x y)) (class_width (uj_class x y)) (length a).
    { by rewrite cc_source_at (proj1 Hx). }
    iEval (rewrite Hn (new_payload_room r _ _ Hr) length_app native_rooms) in "Hroom".
    iDestruct "Hroom" as "[Ha Hb]".
    iApply (wp_uj_copy_units u e links r 0 p x a _ _ _ Hx Hp Hleft Hfit
      ltac:(rewrite /uj_count /ui_length; lia) with "Hfirst Hx Hrecord [Ha]").
    { by rewrite Hzero. }
    iIntros "Hx Hrecord Ha".
    iApply (wp_uj_copy_units u e links r (ui_count x) q y b _ _ _ Hy Hq Hright Hfit
      ltac:(rewrite /uj_count /ui_length; lia) with "Hsecond Hy Hrecord [Hb]").
    { by rewrite Hoffset. }
    iIntros "Hy Hrecord Hb".
    iApply ("Hnext" with "[$Hx $Hy] [Ht Hcount Hhi Hticket Hpad Hrecord Ha Hb]").
    iSplitL "Ht Hcount Hhi Hticket Hpad"; first by iFrame.
    iFrame "Hrecord". iSplit.
    - iPureIntro. by rewrite Hn uj_units_size.
    - iEval (rewrite Hzero) in "Ha". iEval (rewrite Hoffset) in "Hb".
      rewrite /uj_units native_split. by iFrame.
  Qed.
End Writer.
