From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OptionalScope.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion OperatorPhase
  Argument Loan Consumption Realization RealizeEffects.

Section Scope.
  Context {Σ : gFunctors} {W O A E X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable live : A -> iProp Σ.
  Variable acquire : X -> effect W (option O) E.
  Variable body : O -> effect W A E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable fallback : A.
  Variable read : binding Σ X (api_result (option O) E).
  Variable use : binding Σ O (api_result A E).
  Variable drop : binding Σ O unit.

  Definition default_binding (next : binding Σ O (api_result A E)) :=
    optional_binding next (pure_binding (λ _, fallback)).

  Definition scope_binding := chain_binding read (default_binding (cleanup_binding use drop)).

  Lemma realize_scope :
    realizable read -> realizable use -> realizable drop -> realizable scope_binding.
  Proof.
    intros Hread Huse Hdrop. apply realize_chain; first done.
    iIntros ([x|] Φ) "H".
    - by iApply (realize_cleanup _ _ Huse Hdrop x Φ).
    - by iExists (Returned fallback).
  Qed.

  (* A missing value can supply a freely available result, such as a
     Boolean or optional None. The successful path may instead carry
     an independent root, including one aliasing the temporary. *)
  Lemma implement_scope :
    □ live fallback -∗
    loan_operation runtime borrow (accepted_ref hold) acquire read -∗
    loan_operation runtime hold live body use -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime borrow live (λ x, optional_scope release (acquire x) body fallback)
      scope_binding.
  Proof.
    iIntros "#Hmiss #Hread #Huse #Hdrop".
    iApply (chain_consumer with "Hread").
    iIntros "!>" ([x|] w) "Hx Hw".
    - iPoseProof (consume_release runtime hold live body use release drop
        with "Huse Hdrop") as "#Hbody".
      by iApply ("Hbody" $! x w with "Hx Hw").
    - iExists w. by iFrame "Hw Hmiss".
  Qed.
End Scope.
