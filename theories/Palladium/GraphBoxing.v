From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Integral Boxing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionTransition
  FrameBoxing.

(* Sufficient conditions for graph-backed operations that change no
   edges. A cached constructor needs one additional result root even
   if the caller already owns the very same integer. Other bindings
   can implement the same contracts by allocating or running user code. *)
Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable api : expression_runtime W Id.
  Local Notation scalar := (length_value (scalar_bound api)).
  Local Notation size := (raw_length api).

  Lemma graph_scalar :
    (∀ x w, enabled size x w) ->
    (∀ x w r after, size x w r after -> heap after = heap w ∧
      match r with Returned _ => True | Raised e => live (heap w) e end) ->
    (∀ x w r after, size x w r after ->
      extra w None ==∗ extra after (pending r)) ->
    scalar_contract γ heap extra api.
  Proof.
    intros Hen Hrun Hextra δ. iApply implement_action.
    iIntros "!>" (x w) "Hx [Hstate He]". iSplit; first by iPureIntro; apply Hen.
    iIntros (r after Hr). destruct (Hrun _ _ _ _ Hr) as [Hsame Hlive].
    iMod (Hextra _ _ _ _ Hr with "He") as "He".
    iDestruct "Hstate" as (rs) "[Hs _]".
    destruct r as [n|e].
    - iModIntro. iFrame "Hx He". iExists rs. by rewrite Hsame; iFrame.
    - iMod (root_acquire _ _ _ _ Hlive with "Hs") as "[Hs Hr]".
      iModIntro. iFrame "Hx He". iExists _. by rewrite Hsame; iFrame.
  Qed.

  Variable ints : integral_model W Id Id.
  Local Notation make := (box_length (max := scalar_bound api) ints).

  Lemma graph_constructor :
    (∀ n w, ∃ r after, make n w r after) ->
    (∀ n w r after, make n w r after -> heap after = heap w ∧
      live (heap w) (exit_identity r)) ->
    (∀ n w r after, make n w r after ->
      extra w None ==∗ extra after (pending r)) ->
    constructor_contract γ heap extra api ints.
  Proof.
    intros Hen Hrun Hextra δ. iIntros "!>" (n w) "[Ht [Hstate He]]".
    iExists w. iFrame "Ht". iSplit; first by iPureIntro; apply Hen.
    iIntros (r after Hr) "Ht". destruct (Hrun _ _ _ _ Hr) as [Hsame Hlive].
    iMod (Hextra _ _ _ _ Hr with "He") as "He".
    iDestruct "Hstate" as (rs) "[Hs _]".
    iMod (root_acquire _ _ _ _ Hlive with "Hs") as "[Hs Hr]".
    iModIntro. iExists after. iSplit; first done. iFrame "Ht He".
    destruct r as [x|e].
    - iFrame "Hr". iExists _. by rewrite Hsame; iFrame.
    - iSplitR; first done. iExists _. by rewrite Hsame; iFrame.
  Qed.
End Graph.
