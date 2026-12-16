From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Loan ScalarLoan Argument ResultLoan
  Realization RealizeEffects.

Section Scalar.
  Context {Σ : gFunctors} {W A B C E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : C -> iProp Σ.

  (* The continuation can consume the scalar result. Its other input
     remains a loan on both exits. *)
  Lemma scalar_service (step : A -> B -> effect W C E) entry :
    loan_operation runtime (together input scalar) output (λ a,step a.1 a.2) entry -∗
    result_service runtime input scalar output step entry.
  Proof.
    iIntros "#H !>" (a b w) "Ha Hb Hw".
    iApply (run_effect_wand with "(H [Ha Hb] Hw)"); first by iFrame.
    by iIntros (out t _) "[[$ _] $]".
  Qed.

  Variable first : binding Σ A (api_result B E).
  Variable next : binding Σ A (api_result C E).
  Definition then_call := result_entry first (reindex_binding next fst).

  (* A guard or audit may mutate the world, even on success. Run the
     next action in that world, reusing the complete original loan. *)
  Lemma sequence before after :
    loan_operation runtime input scalar before first -∗
    loan_operation runtime input output after next -∗
    loan_operation runtime input output
      (λ a,chain (before a) (λ _,after a)) then_call.
  Proof.
    iIntros "#Hfirst #Hnext".
    iApply (implement_result runtime input scalar output first (reindex_binding next fst)
      before (λ a _,after a) with "Hfirst []").
    iIntros "!>" (a b w) "Ha _ Hw". by iApply ("Hnext" with "Ha Hw").
  Qed.

  Lemma realize_then : realizable first -> realizable next -> realizable then_call.
  Proof. intros Hf Hn. apply realize_result; first done. by apply realize_reindex. Qed.
End Scalar.
