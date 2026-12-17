From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory UnicodeClass UnicodeMaximum.

Local Open Scope Z_scope.

Definition ub_ascii (bs : list byte) := Forall (λ b, byte_val b < 128) bs.

Definition ub_class bs := if decide (ub_ascii bs) then CompactASCII else CompactLatin.

Lemma ub_all bs : ub_ascii bs -> class_limit (ub_class bs) = 127.
Proof. intros H. by rewrite /ub_class decide_True. Qed.

Lemma ub_high bs : ¬ub_ascii bs -> class_limit (ub_class bs) = 255.
Proof. intros H. by rewrite /ub_class decide_False. Qed.

Lemma ub_skip hd rest :
  ub_ascii hd -> ub_class (hd ++ rest) = ub_class rest.
Proof.
  intros Hall. have Hiff : ub_ascii (hd ++ rest) ↔ ub_ascii rest.
  { rewrite /ub_ascii Forall_app. by split; [intros [_ H]|]. }
  unfold ub_class. repeat case_decide; tauto.
Qed.

Section Guard.
  Context `{!refinedcG Σ}.

  (* Only an aligned, nonempty suffix reached past ASCII bytes
     enters the word loop. At that point its guards can also occur
     exactly at the end after processing a full final block. *)
  Definition ub_ready p bs :=
    (□ ∀ hd rest, ⌜bs = (hd ++ rest)%list ∧ ub_ascii hd ∧ rest ≠ [] ∧
      word_aligned (p +ₗ scan_size hd)⌝ -∗ scan_guards (p +ₗ scan_size hd) rest)%I.

  Lemma ub_ready_from_scan p bs :
    scan_guards p bs -∗ ub_ready p bs.
  Proof.
    iIntros "#H !>" (hd rest (-> & Hall & _)).
    by iApply (scan_guards_app _ _ _ Hall with "H").
  Qed.

  Lemma ub_ready_here p bs :
    bs ≠ [] -> word_aligned p -> ub_ready p bs -∗ scan_guards p bs.
  Proof.
    iIntros (Hne Ha) "#H". iPoseProof ("H" $! [] bs) as "Happ".
    change (scan_size []) with 0. rewrite shift_loc_0.
    iApply "Happ". iPureIntro. repeat split; try done. constructor.
  Qed.

  Lemma ub_ready_skip p hd rest :
    ub_ascii hd -> ub_ready p (hd ++ rest) -∗ ub_ready (p +ₗ scan_size hd) rest.
  Proof.
    iIntros (Hhd) "#H !>". iIntros (xs ys (-> & Hall & Hne & Ha)).
    iPoseProof ("H" $! (hd ++ xs)%list ys) as "Happ".
    rewrite scan_size_app -shift_loc_assoc. iApply "Happ".
    iPureIntro. split; first by rewrite assoc. split; first by apply Forall_app. done.
  Qed.
End Guard.
