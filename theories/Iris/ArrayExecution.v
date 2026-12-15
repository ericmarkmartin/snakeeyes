From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  Length SequenceIterator HintExample ArrayDrainExample ArrayClient ArrayEnd ArraySource
  ArrayExecution ArrayOrder ArrayAvailable.
From SnakeEyes.Iris Require Import Methods Ownership GraphTransition RootExchange
  HintExample ArrayClient ArrayEnd ArraySource.

Section Execute.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Local Notation hold := (root γ).
  Local Notation state := (GraphTransition.state (W:=world) γ pool η).

  (* Link the computed answer to the implementation of the collection
     call, including the actual pending indicator on a failed execution. *)
  Lemma execute f n k w :
    let answer := evaluate f n k w in
    hold Source -∗ runtime γ η w None ==∗
      hold Source ∗ success_refs (λ x, ⌜separate x⌝ ∗ hold x)%I answer.1 ∗
      runtime γ η answer.2 (pending answer.1).
  Proof.
    intros answer. exact (exact_call γ η base f n k w _ _ (evaluate_ok f n Source k w)).
  Qed.

  Lemma initial_result f n k xs :
    let answer := evaluate f n k (start xs) in
    hold Source -∗ state (start xs) None ==∗
      hold Source ∗ success_refs hold answer.1 ∗ state answer.2 (pending answer.1) ∗
      roots γ (kept answer.2).
  Proof.
    intros answer. exact (computed γ η base f n k xs _ _ (evaluate_ok f n Source k (start xs))).
  Qed.

  Lemma with_storage n k xs :
    hold Source -∗ state (start xs) None ==∗ ∃ y after,
      ⌜evaluate Available n k (start xs) = (Returned y,after) ∧
        Indexed.contents (arrays (observer base)) k after y = Some xs ∧
        input after = []⌝ ∗
      hold Source ∗ hold y ∗ state after None ∗ roots γ xs.
  Proof.
    destruct (exact_output n k (start xs) base) as (y & after & Hrun & Hout & Hempty & Hkept).
    change (kept after = xs ++ []) in Hkept. rewrite app_nil_r in Hkept.
    iIntros "Hx Hw". iMod (initial_result Available n k xs with "Hx Hw") as "H".
    iModIntro. iExists y,after. iSplit; first done.
    by iEval (rewrite Hrun /= Hkept) in "H".
  Qed.
End Execute.

Section Start.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.

  (* Duplicates, the source, the iterator and even a destination
     identity may occur in the finite input. Every installed slot
     carries a separate root, in addition to both retained handles. *)
  Lemma construct (base : collection_model world obj obj) n k xs :
    ⊢ |==> ∃ γ η y after,
      ⌜evaluate Available n k (start xs) = (Returned y,after) ∧
        Indexed.contents (arrays (observer base)) k after y = Some xs ∧
        input after = []⌝ ∗
      root γ Source ∗ root γ y ∗ GraphTransition.state γ pool η after None ∗ roots γ xs.
  Proof.
    iMod (initialize xs) as (γ η) "[Hx Hw]".
    iExists γ,η. iApply (with_storage γ η base n k xs with "Hx Hw").
  Qed.
End Start.
