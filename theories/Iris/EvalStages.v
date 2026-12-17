From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Evaluation EvalStages.
From SnakeEyes.Iris Require Import Contract Effects Loan ResultLoan Consumption LengthConversion
  ScopedCall Realization RealizeEffects.

Record entries (Σ : gFunctors) (A O E : Type) := Entries {
  locate : binding Σ (environment O) (api_result O E);
  create : binding Σ (environment O * O) (api_result O E);
  enter : binding Σ (environment O * O) (api_result A E);
  resume : binding Σ A (api_result O E);
  drop : binding Σ O unit
}.
Arguments Entries {Σ A O E} _ _ _ _ _.
Arguments locate {Σ A O E} _.
Arguments create {Σ A O E} _.
Arguments enter {Σ A O E} _.
Arguments resume {Σ A O E} _.
Arguments drop {Σ A O E} _.

Section Evaluation.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable p : profile W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable args : environment O -> iProp Σ.
  Variable hold builtins : O -> iProp Σ.
  Variable activation : A -> iProp Σ.
  Variable b : entries Σ A O E.
  Local Notation find := (λ env,Runtime.EvalStages.locate p (global_dict env)).
  Local Notation initialize := (λ a : environment O * O,Runtime.EvalStages.enter p a.1 a.2).

  (* A builtins loan is consumed by the constructor. Dispatch consumes
     the prepared activation even when the evaluator raises. Neither
     token alone needs to give the client an object reference. *)
  Definition primitives :=
    (loan_operation runtime args builtins find (locate b) ∗
     result_service runtime args builtins hold (Runtime.EvalStages.create p) (create b) ∗
     loan_operation runtime (together args hold) activation initialize (enter b) ∗
     consuming runtime activation hold (Runtime.EvalStages.resume p) (resume b) ∗
     drop_value_spec runtime hold (Runtime.EvalStages.drop p) (drop b))%I.
  Definition realized :=
    realizable (locate b) ∧ realizable (create b) ∧ realizable (enter b) ∧
      realizable (resume b) ∧ realizable (drop b).

  Definition acquire := result_entry (locate b) (create b).
  Definition activate := chain_binding (enter b) (resume b).
  Definition entry := ScopedCall.entry acquire activate (drop b).

  Theorem implement :
    primitives -∗ loan_operation runtime args hold (evaluate p) entry.
  Proof.
    iIntros "(Hlocate & Hcreate & Henter & Hresume & Hdrop)".
    iApply (ScopedCall.implement runtime args hold hold acquire activate (drop b)
      (Runtime.EvalStages.acquire p) (Runtime.EvalStages.activate p) (Runtime.EvalStages.drop p)
      with "[Hlocate Hcreate] [Henter Hresume] Hdrop").
    - by iApply (implement_result runtime args builtins hold (locate b) (create b)
        find (Runtime.EvalStages.create p) with "Hlocate Hcreate").
    - by iApply (chain_consumer runtime (together args hold) activation hold
        (enter b) (resume b) initialize (Runtime.EvalStages.resume p) with "Henter Hresume").
  Qed.

  Theorem realize : realized -> realizable entry.
  Proof.
    intros (Hlocate & Hcreate & Henter & Hresume & Hdrop).
    apply ScopedCall.realize; [by apply realize_result|by apply realize_chain|done].
  Qed.
End Evaluation.
