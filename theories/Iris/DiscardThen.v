From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DiscardThen.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Loan ScalarLoan
  ResultLoan LengthConversion Consumption Realization RealizeEffects.

Section Follow.
  Context {Σ : gFunctors} {W A B X K E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable part : K -> iProp Σ.
  Variable hold : X -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable select : A -> K.
  Variable call : binding Σ A (api_result X E).
  Variable drop : binding Σ X unit.
  Variable resume : binding Σ K (api_result B E).

  Definition discarded :=
    cleanup_binding (pure_binding (E:=E) (λ _ : X,tt)) drop.
  Definition after_call := dependent_binding (λ a : A * X,
    chain_binding (reindex_binding discarded snd)
      (reindex_binding resume (λ _ : unit,select a.1))).
  Definition entry := result_entry call after_call.

  Lemma discarded_ok release :
    drop_value_spec runtime hold release drop -∗
    consuming runtime hold scalar (discard release) discarded.
  Proof.
    iIntros "#Hdrop". iApply (consume_release runtime hold scalar
      (λ _,succeed tt) _ release drop with "[] Hdrop").
    iIntros "!>" (x w) "Hx Hw". iExists w. by iFrame.
  Qed.

  (* Return the original loan after the second call, even on failure.
     The continuation can use just one subresource of that loan. *)
  Theorem implement first release next :
    (∀ a,input a -∗ part (select a) ∗ (part (select a) -∗ input a)) ->
    loan_operation runtime input hold first call -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime part output next resume -∗
    loan_operation runtime input output
      (λ a,followed (first a) release (next (select a))) entry.
  Proof.
    intros Hpart. iIntros "#Hcall #Hdrop #Hnext".
    iPoseProof (discarded_ok release with "Hdrop") as "#Hdiscard".
    iApply (implement_result runtime input hold output call after_call first
      (λ a x,chain (discard release x) (λ _,next (select a))) with "Hcall []").
    iIntros "!>" (a x w) "Ha Hx Hw".
    iApply (run_chain runtime discarded (reindex_binding resume (λ _ : unit,select a))
      x (discard release x) (λ _,next (select a)) w _ _ with "[Ha Hx Hw]").
    - iApply (run_effect_frame with "Ha (Hdiscard Hx Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([] mid _) "[Ha _] Hw". iDestruct (Hpart with "Ha") as "[Hkey Hback]".
      iApply (run_effect_wand with "(Hnext Hkey Hw)").
      iIntros (out t _) "[Hkey $]". by iApply "Hback".
  Qed.

  Lemma realize :
    realizable call -> realizable drop -> realizable resume -> realizable entry.
  Proof.
    intros Hcall Hdrop Hr.
    have Hd : realizable discarded by apply realize_cleanup; [apply realize_pure|done].
    apply realize_result; first done.
    intros [a x] Φ.
    exact (realize_chain _ _ Hd (realize_reindex _ (λ _ : unit,select a) Hr) x Φ).
  Qed.
End Follow.
