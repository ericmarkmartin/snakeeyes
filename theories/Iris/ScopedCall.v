From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ScopedCall.
From SnakeEyes.Iris Require Import Contract Loan ResultLoan LengthConversion Realization.

(* The caller's input remains available to both operations. The
   temporary is lent to the inner call and released on either exit. *)
Section Scope.
  Context {Σ : gFunctors} {W A X B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : X -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable first : binding Σ A (api_result X E).
  Variable call : binding Σ (A * X) (api_result B E).
  Variable drop : binding Σ X unit.

  Definition entry := result_entry first (release_entry call drop).

  Theorem implement acquire next release :
    loan_operation runtime input hold acquire first -∗
    loan_operation runtime (together input hold) output (λ a,next a.1 a.2) call -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime input output (λ a,scoped (acquire a) (next a) release) entry.
  Proof.
    iIntros "#Hfirst #Hcall #Hdrop".
    iApply (implement_result runtime input hold output first (release_entry call drop)
      acquire (λ a x,cleanup release x (next a x)) with "Hfirst []").
    by iApply (release_result runtime input hold output call drop next release
      with "Hcall Hdrop").
  Qed.

  Lemma realize :
    realizable first -> realizable call -> realizable drop -> realizable entry.
  Proof.
    intros Hfirst Hcall Hdrop. apply realize_result; first done. by apply realize_release.
  Qed.
End Scope.
