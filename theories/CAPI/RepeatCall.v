From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RepeatCall.
From SnakeEyes.Iris Require Import Contract ReuseInput RepeatCall.
From SnakeEyes.CAPI Require Import Binary Binding Reference ObjectCall WithTemporary KeyedTemporary.

Section Pair.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable keep : iProp Σ.
  Variable valid : W -> Prop.
  Variable action : effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition pair_service fn p q : iProp Σ :=
    (□ ∀ w, ⌜valid w⌝ -∗ keep -∗ runtime w None -∗
       WP call_pair fn p q {{ v, keep ∗ object_post runtime owned (action w) v }})%I.

  Definition two_args (fn : loc) (pq : loc * loc) := call_pair fn pq.1 pq.2.

  Lemma repeatable_pair fn p q :
    pair_service fn p q ⊣⊢ repeatable runtime owned pointer_value keep valid action
      (projected_binding (two_args fn) id) (p,q).
  Proof.
    iSplit; iIntros "#H !>" (w Hready) "Hkeep Hw".
    - rewrite -(object_resources_equiv runtime owned (two_args fn) action (p,q) w keep).
      by iApply ("H" with "[//] Hkeep Hw").
    - iPoseProof ("H" $! w with "[//] Hkeep Hw") as "Hcall".
      by iEval (rewrite -(object_resources_equiv runtime owned (two_args fn) action (p,q) w keep))
        in "Hcall".
  Qed.

  Theorem wp_repeat_pair client fn drop p q w :
    ready_again action valid w ->
    fntbl_entry client (with_keyed_temporary_using OriginalInput fn fn drop) -∗
    pair_service fn p q -∗ decref_spec runtime owned release drop -∗
    owned_test owned wp_if_precond -∗ keep -∗ runtime w None -∗
    WP call_pair client p q {{ v, keep ∗ object_post runtime owned (twice action release w) v }}.
  Proof.
    iIntros (Hready) "Hfn Hcall Hdrop Htest Hkeep Hw".
    iEval (rewrite repeatable_pair) in "Hcall". iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_twice runtime owned pointer_value wp_if_precond keep valid action release
      (projected_binding (two_args fn) id) (p,q) w
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt)) Hready
      with "Hcall Hdrop Htest Hkeep Hw") as "H".
    iPoseProof (wp_with_keyed_temporary_using OriginalInput client fn fn drop p q
      (post runtime owned pointer_value keep action release w) with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Pair.
