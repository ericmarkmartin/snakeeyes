From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing.
From SnakeEyes.CPython Require Import SharedCount ExactCounts.

Section Display.
  Context `{Countable Id}.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (rows : list (Id * Z)).

  (* A finite count snapshot may list objects in any order. Each live
     object needs one row, including ones with many incoming edges. *)
  Definition displays_counts h rs rows :=
    NoDup rows.*1 ∧ list_to_set rows.*1 = dom (records h) ∧
    (λ x, (x,exact_value outside fixed h rs x)) <$> rows.*1 = rows.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.

  Definition count_rows rows :=
    ([∗ list] xn ∈ rows, count_words (ptr xn.1) xn.2)%I.

  Lemma displayed_counts h rs rows :
    displays_counts h rs rows ->
    exact_counts outside fixed ptr h rs ⊣⊢ count_rows rows.
  Proof.
    intros (Hdup & Hdom & Hvalue).
    have Hex : exact_counts outside fixed ptr h rs ⊣⊢
      ([∗ map] x ↦ _ ∈ records h, count_words (ptr x) (exact_value outside fixed h rs x))%I.
    { by rewrite /records big_sepM_omap. }
    rewrite Hex big_sepM_dom -Hdom big_sepS_list_to_set //.
    by rewrite -{2}Hvalue /count_rows (big_sepL_fmap (λ x, (x,exact_value outside fixed h rs x))).
  Qed.
End Display.
