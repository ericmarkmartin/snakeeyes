From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Loan ResultLoan Consumption.

Section Relinquish.
  Context {Σ : gFunctors} {W A B C E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable extra : B -> iProp Σ.
  Variable output : C -> iProp Σ.

  (* Consumers may simply give up their borrowed input without
     releasing an object. A release protocol requires an owned root. *)
  Lemma relinquish (action : A -> B -> effect W C E) entry :
    loan_operation runtime (together input extra) output (λ a,action a.1 a.2) entry -∗
    result_service runtime input extra output action entry.
  Proof.
    iIntros "#H !>" (a b w) "Ha Hb Hw".
    iApply (run_effect_wand with "(H [Ha Hb] Hw)"); first by iFrame.
    by iIntros (out t _) "[[$ _] $]".
  Qed.

  Lemma consume_loan (action : B -> effect W C E) entry :
    loan_operation runtime extra output action entry -∗
    consuming runtime extra output action entry.
  Proof.
    iIntros "#H !>" (b w) "Hb Hw".
    iApply (run_effect_wand with "(H Hb Hw)"). by iIntros (out t _) "[_ $]".
  Qed.
End Relinquish.
