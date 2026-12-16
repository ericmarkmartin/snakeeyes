From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RequiredRead.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Argument OperatorPhase
  ResultLoan Realization.

Section Read.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable read : binding Σ A (api_result (option O) E).
  Variable miss : binding Σ A (api_result O E).

  (* A hit is itself an owned reference. A miss retains the input
     loan, which is used to construct the exception. *)
  Definition require_hit := dependent_binding (λ a : A * option O,
    match a.2 with
    | Some x => pure_binding (λ _,x)
    | None => reindex_binding miss fst
    end).
  Definition entry := result_entry read require_hit.

  Lemma implement probe missing :
    loan_operation runtime input (accepted_ref hold) probe read -∗
    loan_operation runtime input hold (λ a,reject (missing a)) miss -∗
    loan_operation runtime input hold (λ a,required (probe a) (missing a)) entry.
  Proof.
    iIntros "#Hread #Hmiss".
    iApply (implement_result runtime input (accepted_ref hold) hold read require_hit probe
      (λ a hit,match hit with Some x => succeed x | None => reject (missing a) end)
      with "Hread []").
    iIntros "!>" (a [x|] w) "Ha Hx Hw".
    - iExists w. by iFrame.
    - by iApply ("Hmiss" with "Ha Hw").
  Qed.

  Lemma realize :
    realizable read -> realizable miss -> realizable entry.
  Proof.
    intros Hr Hm. apply realize_result; first done.
    intros [a [x|]] Φ; last exact (Hm a Φ).
    iIntros "H". iModIntro. by iExists (Returned x).
  Qed.
End Read.
