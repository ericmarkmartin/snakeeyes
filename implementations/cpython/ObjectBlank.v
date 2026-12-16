From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Immortal GCHeader GCReference InitVar.

Local Open Scope Z_scope.

Section Blank.
  Context `{!refinedcG Σ}.

  Lemma close_type_space p t : type_word p t -∗ type_space p.
  Proof.
    iIntros "[$ [%Halign Hword]]". by iApply (forget_pointer with "Hword").
  Qed.

  Lemma close_count_space p n : full_count p n 1 -∗ count_space p.
  Proof.
    iIntros "(#Hb & %Halign & %raw & %Hraw & Hword)".
    iPoseProof (forget_int _ _ _ _ Halign Hraw with "Hword") as "Hword".
    iEval (rewrite /full_word /GetMemberLoc /= shift_loc_0) in "Hword".
    by iFrame "Hb Hword".
  Qed.

  Lemma close_size_space p n : size_word p n -∗ size_space p.
  Proof.
    iIntros "($ & %Halign & %raw & %Hraw & Hword)".
    by iApply (forget_int _ _ _ _ Halign Hraw with "Hword").
  Qed.

  Lemma close_variable_header p t n :
    full_count p 0 1 -∗ type_word p t -∗ size_word p n -∗ blank_header p (Some n).
  Proof.
    iIntros "Hcount Htype Hsize". iSplitL "Htype"; first by iApply close_type_space.
    iSplitL "Hcount"; first by iApply close_count_space. by iApply close_size_space.
  Qed.
End Blank.
