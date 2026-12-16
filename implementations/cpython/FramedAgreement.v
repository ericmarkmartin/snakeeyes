From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackObservation
  StackGraph CallbackFrames NestedCalls NestedGraph NestedFrames.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance WrappedInstance
  WrappedRefinement StackAgreement.

Local Open Scope nat_scope.

(* A client may verify either entry with an ordinary Python body,
   even at just some of its call sites. Its proof can be used when
   both entries are instead the generated C functions, with the
   installed CPython wrapper and reference-counting code. *)
Section Replacement.
  Variable depth : nat.
  Variable fails : bool.
  Variable use_python : PythonCallbacks.policy unit nat.
  Local Notation source := (framed_program depth fails use_python).
  Local Notation target := (wrapped_program depth fails).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,[]),wrapped_start),None).
  Local Notation observe := (observation depth fails handles 1 nested_tail []).

  Theorem replace_callbacks P :
    adequate (Λ:=stack_language source) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s).
  Proof.
    intros Hclient. destruct (wrapper_safe depth fails) as [Hpost Hsafe].
    constructor; last done. intros threads s r Hrun.
    have Hobs := Hpost threads s r Hrun. split; last done.
    destruct (observable _ _ _ _ _ _ _ _ Hobs) as [Hr [Hpending _]].
    rewrite Hpending. apply (stack_observe _ _ _ _ _ tt Hclient).
    apply framed_returns. exact (proj1 (source_exact _ _ _) Hr).
  Qed.

  Theorem replacement_exits log :
    fits_stack selected depth fails ->
    ∀ r, stack_terminates source top (tt,None) r tt <->
      ∃ τ, stack_terminates target top (((tt,log),wrapped_start),None) r ((tt,log),τ).
  Proof.
    intros Hbound r. rewrite -(installed_agreement _ _ _ Hbound r) source_exact.
    apply framed_returns.
  Qed.
End Replacement.

(* No native dispatch at all is required in the source proof. *)
Corollary from_python depth fails :
  adequate (Λ:=stack_language (wrapped_program depth fails)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),wrapped_start),None)
    (λ r s, (r = nested_result fails ∧ s.2 = pending r ∧
        stack_graph_exit (stack_semantics (framed_program depth fails PythonCallbacks.all))
          (nest_heap depth) 13 [10;thunk_id depth] tt r tt) ∧
      observation depth fails handles 1 nested_tail [] r s).
Proof. exact (replace_callbacks _ _ _ _ (framed_safe depth fails PythonCallbacks.all)). Qed.
