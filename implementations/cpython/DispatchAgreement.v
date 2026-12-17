From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackObservation
  StackGraph CallbackFrames NestedCalls NestedGraph NestedFrames.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance NestedRuns StackAgreement
  FramedAgreement DispatchInstance DispatchRealization.

Local Open Scope nat_scope.

(* Space above the separately checked Echo leaf. Each relay uses
   96 bytes. On failure the last relay invokes the missing callable. *)
Definition fits_dispatch depth (fails : bool) :=
  (8192 + 96 * (if fails then S (S depth) else S depth) ≤ max_alloc_end)%Z.

Section Agreement.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (routed_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),routed_start),None).
  Local Notation low := (stack_terminates target top initial).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem routed_projection r u :
    low r u -> source_run depth fails r ∧ u.1 = (tt,log) ∧ observe r (u,pending r).
  Proof.
    intros Hrun.
    have Hobs := stack_observe _ _ _ _ _ _ (routed_safe depth fails direct log) Hrun.
    destruct (observable _ _ _ _ _ _ _ _ Hobs) as (Hr & _ & Hlog). by split_and!.
  Qed.

  Theorem routed_agreement :
    fits_dispatch depth fails ->
    ∀ r, source_run depth fails r <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom r. split.
    - intros Hr. apply source_exact in Hr as ->.
      have Hlimit : (8192 + 16 * call_space 6 depth fails ≤ max_alloc_end)%Z.
      { unfold fits_dispatch in Hroom. unfold call_space. destruct fails; lia. }
      destruct (reaches_dispatch depth fails handles symbols_here dispatch_sites
        (slot_choice direct) routed_start 1 nested_tail (routed_link direct) log
        (leaf_end routed_start) (λ _, routed_leaf)
        (reserve_at_start routed_start _ eq_refl Hlimit)) as (τ & Hrun & _).
      by exists τ.
    - intros [τ Hrun]. exact (proj1 (routed_projection _ _ Hrun)).
  Qed.

  Variable use_python : PythonCallbacks.policy unit nat.
  Local Notation source := (framed_program depth fails use_python).

  Theorem routed_replacement P :
    adequate (Λ:=stack_language source) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s).
  Proof.
    intros H. exact (transfer_framed _ _ _ _ _ _ _ H (routed_safe depth fails direct log)).
  Qed.

  Theorem routed_exits :
    fits_dispatch depth fails ->
    ∀ r, stack_terminates source top (tt,None) r tt <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom r. rewrite -(routed_agreement Hroom r) source_exact. apply framed_returns.
  Qed.
End Agreement.

Corollary python_to_vector depth fails direct :
  adequate (Λ:=stack_language (routed_program depth fails direct)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),routed_start),None)
    (λ r s, (r = nested_result fails ∧ s.2 = pending r ∧
        stack_graph_exit (stack_semantics (framed_program depth fails PythonCallbacks.all))
          (nest_heap depth) 13 [10;thunk_id depth] tt r tt) ∧
      observation depth fails handles 1 nested_tail [] r s).
Proof. exact (routed_replacement _ _ _ _ _ _ (framed_safe depth fails PythonCallbacks.all)). Qed.

(* Adjacent thunk identifiers have opposite parity. The same chain
   therefore uses direct calls and the slower fallback route. *)
Example alternating_exits (fails : bool) r :
  stack_terminates (framed_program 1000 fails PythonCallbacks.all)
    (Dispatching 13 [10;thunk_id 1000] []) (tt,None) r tt <->
  ∃ τ, stack_terminates (routed_program 1000 fails (λ _ x, Nat.even x))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),routed_start),None) r ((tt,[]),τ).
Proof. apply routed_exits. by destruct fails; vm_compute. Qed.
