From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackGraph CallbackFrames
  NestedCalls NestedGraph NestedFrames.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance NestedRuns FramedAgreement
  DispatchInstance DispatchRealization DispatchProfile DispatchAgreement ThreadInstance.

Local Open Scope nat_scope.

Lemma thread_fits depth fails :
  fits_linked true true depth fails -> fits_profile thread_table depth fails.
Proof.
  intros Hbound. unfold fits_profile.
  have Hspace : helper_space dispatch_sites thread_table = 2 by vm_compute.
  rewrite Hspace. unfold fits_linked in Hbound. unfold call_space. destruct fails; lia.
Qed.

Section Thread.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (routed_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation low s := (stack_terminates target top (((tt,log),s),None)).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  (* No stack slots are needed for _PyThreadState_GET. The bounds
     used by the two previously linked helpers suffice. *)
  Theorem install_thread :
    fits_linked true true depth fails ->
    ∀ r, (∃ τ, low checked_start r ((tt,log),τ)) <->
         (∃ τ, low thread_table r ((tt,log),τ)).
  Proof.
    intros Hbound r.
    exact (iff_trans (iff_sym (linked_agreement true true depth fails direct log Hbound r))
      (profile_agreement _ thread_profile depth fails direct log (thread_fits _ _ Hbound) r)).
  Qed.

  Theorem thread_exits use_python :
    fits_linked true true depth fails ->
    ∀ r, stack_terminates (framed_program depth fails use_python) top (tt,None) r tt <->
      ∃ τ, low thread_table r ((tt,log),τ).
  Proof.
    intros Hbound. exact (profile_exits _ thread_profile depth fails direct log use_python
      (thread_fits _ _ Hbound)).
  Qed.

  Theorem python_to_thread :
    adequate (Λ:=stack_language target) NotStuck top (((tt,log),thread_table),None)
      (λ r s, (r = nested_result fails ∧ s.2 = pending r ∧
          stack_graph_exit (stack_semantics (framed_program depth fails PythonCallbacks.all))
            (nest_heap depth) 13 [10;thunk_id depth] tt r tt) ∧ observe r s).
  Proof.
    exact (profile_replacement _ thread_profile depth fails direct log _ _
      (framed_safe depth fails PythonCallbacks.all)).
  Qed.
End Thread.

Example alternating_thread (fails : bool) r :
  stack_terminates (framed_program 1000 fails PythonCallbacks.all)
    (Dispatching 13 [10;thunk_id 1000] []) (tt,None) r tt <->
  ∃ τ, stack_terminates (routed_program 1000 fails (λ _ x, Nat.even x))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),thread_table),None) r ((tt,[]),τ).
Proof. apply thread_exits. by destruct fails; vm_compute. Qed.
