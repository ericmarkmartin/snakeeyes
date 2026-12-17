From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EvalInvocation.
From SnakeEyes.Iris Require Import Contract Effects Loan ResultLoan Consumption
  LengthConversion ScopedCall Realization RealizeEffects.

Record entries (Σ : gFunctors) (X A O E : Type) := Entries {
  create : binding Σ X (api_result O E);
  initialize : binding Σ (X * O) (api_result A E);
  dispatch : binding Σ A (api_result O E)
}.
Arguments Entries {Σ X A O E} _ _ _.
Arguments create {Σ X A O E} _.
Arguments initialize {Σ X A O E} _.
Arguments dispatch {Σ X A O E} _.

Section Call.
  Context {Σ : gFunctors} {W X A O E : Type}.
  Variable p : profile W A O E.
  Variable req : X -> request O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable activation : A -> iProp Σ.
  Variable b : entries Σ X A O E.
  Local Notation make := (λ x,build p (constructor (req x))).
  Local Notation prepare := (λ a : X * O,Runtime.EvalInvocation.initialize p
    (setup_for (req a.1) a.2)).

  (* A frame transfers its activation to dispatch. The caller keeps
     the original input loans, including any prepared keyword vector. *)
  Definition primitives :=
    (loan_operation runtime input hold make (create b) ∗
     loan_operation runtime (together input hold) activation prepare (initialize b) ∗
     consuming runtime activation hold (Runtime.EvalInvocation.dispatch p) (dispatch b))%I.
  Definition realized :=
    realizable (create b) ∧ realizable (initialize b) ∧ realizable (dispatch b).

  Variable drop : O -> option E -> W -> W -> Prop.
  Variable dec : binding Σ O unit.

  Definition activate := chain_binding (initialize b) (dispatch b).
  Definition entry := ScopedCall.entry (create b) activate dec.

  Theorem implement :
    primitives -∗ drop_value_spec runtime hold drop dec -∗
    loan_operation runtime input hold (λ x,call p drop (req x)) entry.
  Proof.
    iIntros "(#Hcreate & #Hinit & #Hdispatch) #Hdrop".
    iApply (ScopedCall.implement runtime input hold hold (create b) activate dec
      make (λ x,Runtime.EvalInvocation.activate p (req x)) drop
      with "Hcreate [] Hdrop").
    by iApply (chain_consumer runtime (together input hold) activation hold
      (initialize b) (dispatch b) prepare (Runtime.EvalInvocation.dispatch p)
      with "Hinit Hdispatch").
  Qed.

  Lemma realize : realized -> realizable dec -> realizable entry.
  Proof.
    intros (Hc & Hi & Hd) Hdec. apply ScopedCall.realize; [done|by apply realize_chain|done].
  Qed.
End Call.
