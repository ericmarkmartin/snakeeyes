From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import StackWP StackRuns NestedCalls NestedClient.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance WrappedInstance.

Local Open Scope nat_scope.

Section Wrapper.
  Variable depth : nat.
  Variable fails : bool.
  Local Notation p := (wrapped_program depth fails).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,[]),wrapped_start),None).
  Local Notation low := (stack_terminates p top initial).
  Local Notation observe := (observation depth fails handles 1 nested_tail []).
  Local Notation safe := (chain_safe selected depth fails handles symbols_here
    wrapped_start 1 nested_tail []).

  Theorem wrapper_safe : safe.
  Proof. apply safety; first exact wrapped_link. split; first done. by left. Qed.

  (* The source theorem is independent of the function table. The
     target theorem adds observations of the count and pending error. *)
  Theorem linked_client :
    adequate (Λ:=stack_language p) NotStuck top initial
      (λ r s, client_exit depth fails r (tt,s.2) ∧ observe r s).
  Proof.
    exact (transfer _ _ _ _ _ _ _ _ _ _ (client_safe depth fails) wrapper_safe).
  Qed.

  Definition same_answers :=
    ∀ r, source_run depth fails r <->
      ∃ τ, low r ((tt,[]),τ) ∧ τ.(st_heap) = expected_heap depth fails.

  Theorem agreement_from_execution : finishes depth fails -> same_answers.
  Proof. exact (agreement _ _ _ _ _ _ _ _ _ _ wrapper_safe). Qed.
End Wrapper.

Theorem deep_agreement fails : same_answers 20 fails.
Proof.
  apply agreement_from_execution.
  destruct fails; [exact many_wrappers_raising|exact many_wrappers].
Qed.
