From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError ExtendLoan.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Loan ResultLoan OnError
  LengthConversion Realization RealizeEffects.

Section Extend.
  Context {Σ : gFunctors} {W E A B C D : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable old : B -> iProp Σ.
  Variable extra : C -> iProp Σ.
  Variable all : D -> iProp Σ.
  Variable pack : B -> C -> D.
  Variable first : binding Σ A (api_result B E).
  Variable more : binding Σ (A * B) (api_result C E).
  Variable drop : binding Σ B unit.

  Definition guard := on_error_binding more (reindex_binding drop snd).
  Definition step := dependent_binding (λ a : A * B,
    chain_binding guard (pure_binding (pack a.2))).
  Definition entry := result_entry first step.

  (* Both acquisitions may read the original input. The second borrows
     the first result, which is returned in the packed output on success.
     The caller never has to clean up a partially built output. *)
  Theorem implement acquire next release :
    (∀ b c,old b -∗ extra c -∗ all (pack b c)) ->
    loan_operation runtime input old acquire first -∗
    loan_operation runtime (together input old) extra next more -∗
    drop_value_spec runtime old release drop -∗
    loan_operation runtime input all
      (λ a,extend pack release (acquire a) (λ b,next (a,b))) entry.
  Proof.
    intros Hpack. iIntros "#Hfirst #Hmore #Hdrop".
    iApply (implement_result runtime input old all first step acquire
      (λ a b,chain (on_error release b (next (a,b))) (λ c,succeed (pack b c)))
      with "Hfirst []").
    iIntros "!>" (a b w) "Ha Hb Hw".
    iPoseProof ("Hmore" $! (a,b) w with "[Ha Hb] Hw") as "H"; first by iFrame.
    iPoseProof (run_on_error runtime (λ p : A * B,old p.2) (λ p,release p.2)
      more (reindex_binding drop snd) (a,b) (next (a,b)) w
      (λ out,input a ∗ success_refs extra out)%I with "[] [H]") as "Hg".
    { iIntros "!>" ([a' b'] err t) "Hb Hw". by iApply ("Hdrop" with "Hb Hw"). }
    { iApply (run_effect_wand with "H"). iIntros (out t _) "[[Ha Hb] Hr]". by iFrame. }
    iApply (run_chain runtime guard (pure_binding (pack b)) (a,b)
      (on_error release b (next (a,b))) (λ c,succeed (pack b c)) w _ _ with "Hg").
    - by iIntros (e u _) "[_ [$ _]]".
    - iIntros (c u _) "[Hb [Ha Hc]] Hw". iExists u. iFrame.
      iSplit; first done. by iApply (Hpack with "Hb Hc").
  Qed.

  Lemma realize :
    realizable first -> realizable more -> realizable drop -> realizable entry.
  Proof.
    intros Hf Hm Hd. apply realize_result; first done.
    have Hg : realizable guard by apply realize_on_error; [done|by apply realize_reindex].
    intros [a b] Φ. exact (realize_chain _ _ Hg (realize_pure (pack b)) (a,b) Φ).
  Qed.
End Extend.
