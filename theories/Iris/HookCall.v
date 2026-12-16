From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects HookBody.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Argument OperatorPhase
  ResultLoan ScalarLoan LengthConversion Consumption Realization RealizeEffects.
Require SnakeEyes.Iris.RequiredRead SnakeEyes.Iris.DiscardThen.

Section Hook.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation maybe := (accepted_ref hold).
  Local Notation reply := (api_result O E).
  Variable read : binding Σ O (api_result (option O) E).
  Variable miss : binding Σ O reply.
  Variable call : binding Σ (hook_args O) reply.
  Variable drop : binding Σ O unit.

  Definition require_hit := RequiredRead.require_hit miss.
  Definition refresh_entry := RequiredRead.entry read miss.

  Lemma refresh_ok :
    loan_operation runtime hold maybe (probe p) read -∗
    loan_operation runtime hold hold (λ name,reject (missing p name)) miss -∗
    loan_operation runtime hold hold (refresh p) refresh_entry.
  Proof. exact (RequiredRead.implement runtime hold hold read miss (probe p) (missing p)). Qed.

  Lemma realize_refresh :
    realizable read -> realizable miss -> realizable refresh_entry.
  Proof. exact (RequiredRead.realize read miss). Qed.

  Definition borrowed (a : hook_args O) :=
    (hold (key a) ∗ hold (fromlist a) ∗ hold (globals a) ∗ hold (function a))%I.

  Definition discarded := DiscardThen.discarded (E:=E) drop.
  Definition after_call := DiscardThen.after_call key drop refresh_entry.
  Definition hook_entry := DiscardThen.entry key call drop refresh_entry.

  Lemma discarded_ok :
    drop_value_spec runtime hold (release p) drop -∗
    consuming runtime hold scalar (discard p) discarded.
  Proof. exact (DiscardThen.discarded_ok runtime hold drop (release p)). Qed.

  (* The hook's result may have a finalizer which changes the module
     mapping. Retire it before doing the fresh read with the saved key. *)
  Theorem hook_ok :
    loan_operation runtime borrowed hold (invoke p) call -∗
    loan_operation runtime hold maybe (probe p) read -∗
    loan_operation runtime hold hold (λ name,reject (missing p name)) miss -∗
    drop_value_spec runtime hold (release p) drop -∗
    loan_operation runtime borrowed hold (run_hook p) hook_entry.
  Proof.
    iIntros "#Hcall #Hread #Hmiss #Hdrop".
    iPoseProof (refresh_ok with "Hread Hmiss") as "#Hrefresh".
    iApply (DiscardThen.implement runtime borrowed hold hold hold key call drop refresh_entry
      (invoke p) (release p) (refresh p) with "Hcall Hdrop Hrefresh").
    iIntros (a) "[$ Hrest]". iIntros "$". by iFrame.
  Qed.

  Lemma realize_hook :
    realizable call -> realizable read -> realizable miss -> realizable drop ->
    realizable hook_entry.
  Proof.
    intros Hcall Hread Hmiss Hdrop.
    exact (DiscardThen.realize key call drop refresh_entry Hcall Hdrop
      (realize_refresh Hread Hmiss)).
  Qed.
End Hook.
