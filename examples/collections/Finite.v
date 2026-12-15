From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Collections
  SequenceIterator HintExample ArrayDrainExample ArrayClient ArrayEnd ArraySource
  ArrayExecution ArrayAvailable.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Iteration.

Section Finite.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.

  (* A finite input gives a definite outcome, including on allocation
     or iterator failure. No successful simulation premise is required. *)
  Lemma wp_finite f n k client api q w :
    let outcome := evaluate f n k w in
    safe w ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base f n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q Source ∗
      new_ref_result runtime owned outcome.1 outcome.2 v }}.
  Proof.
    intros outcome Hsafe.
    apply (wp_iterate (protocol f n) (observer base) custom runtime receiver owned k
      client api q Source w _ _ (routed_source base k w Hsafe) (evaluate_ok f n Source k w)).
    intros y Hy. apply (exact_result base f n k Source w).
    apply (evaluate_ok f n Source k w). by split.
  Qed.

  Lemma wp_ordered n k client api q xs :
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    collect_spec (profile base Available n) runtime receiver owned (sequence_op k) api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ∃ dst after,
      optional_ref owned (Some dst) v ∗ runtime after None ∗
      ⌜Indexed.contents (arrays (profile base Available n)) k after dst = Some xs ∧
        input after = [] ∧ kept after = xs⌝ }}.
  Proof.
    destruct (exact_output n k (start xs) base) as (dst & after & Hrun & Hout & He & Hkept).
    change (kept after = xs ++ []) in Hkept. rewrite app_nil_r in Hkept.
    iIntros "Hfn Hapi Hq Hw".
    iPoseProof (wp_finite Available n k client api q (start xs) (safe_start xs)
      with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iExists dst,after. iEval (rewrite Hrun /=) in "H".
    iDestruct "H" as "[$ $]". iPureIntro. split; first exact Hout. done.
  Qed.
End Finite.
