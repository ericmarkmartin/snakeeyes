From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackObservation
  StackGraph CallbackFrames NestedCalls NestedGraph NestedFrames.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance NestedRuns StackAgreement
  FramedAgreement DispatchHeap DispatchInstance DispatchRealization DispatchProfile NestedStack DispatchBinding.

Local Open Scope nat_scope.

(* Space above the separately checked Echo leaf. Each relay uses
   96 bytes. On failure the last relay invokes the missing callable. *)
Definition fits_linked (checker mask : bool) depth (fails : bool) :=
  ((if checker then 8224 else if mask then 8208 else 8192) + 96 * (if fails then S (S depth) else S depth) ≤ max_alloc_end)%Z.

Definition fits_vector := fits_linked false.
Definition fits_dispatch := fits_vector false.

Definition linked_profile checker mask : dispatch_profile (linked_table checker mask) :=
  {| profile_link := linked_installation checker mask;
     profile_reject := chain_default;
     profile_failure := default_rejection _ _ _ _ _ _ _ (linked_installation checker mask (λ _ _,false))
       (linked_occurrence checker mask);
     profile_leaf := λ _, vector_end checker (linked_table checker mask);
     profile_error_steps := default_path _ _;
     profile_steps := linked_leaf checker mask;
     profile_reserve := λ _ k, vector_reserve checker (linked_table checker mask) k eq_refl |}.

Lemma linked_fits checker mask depth fails :
  fits_linked checker mask depth fails ->
  fits_profile (linked_table checker mask) depth fails.
Proof.
  unfold fits_profile, fits_linked. rewrite helper_temporary.
  unfold call_space. destruct checker, mask, fails; lia.
Qed.

Section Agreement.
  Variable checker mask : bool.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (routed_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),linked_table checker mask),None).
  Local Notation low := (stack_terminates target top initial).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem linked_projection r u :
    low r u -> source_run depth fails r ∧ u.1 = (tt,log) ∧ observe r (u,pending r).
  Proof. exact (profile_projection _ (linked_profile checker mask) _ _ _ _ r u). Qed.

  Theorem linked_agreement :
    fits_linked checker mask depth fails ->
    ∀ r, source_run depth fails r <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros H. exact (profile_agreement _ (linked_profile checker mask) _ _ direct _
      (linked_fits _ _ _ _ H)).
  Qed.

  Variable use_python : PythonCallbacks.policy unit nat.
  Local Notation source := (framed_program depth fails use_python).

  Theorem linked_replacement P :
    adequate (Λ:=stack_language source) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s).
  Proof.
    exact (profile_replacement _ (linked_profile checker mask) depth fails direct log use_python P).
  Qed.

  Theorem linked_exits :
    fits_linked checker mask depth fails ->
    ∀ r, stack_terminates source top (tt,None) r tt <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom r. rewrite -(linked_agreement Hroom r) source_exact. apply framed_returns.
  Qed.
End Agreement.

Definition vector_projection := linked_projection false.
Definition vector_agreement := linked_agreement false.
Definition vector_replacement := linked_replacement false.
Definition vector_exits := linked_exits false.

Definition routed_projection := vector_projection false.
Definition routed_agreement := vector_agreement false.
Definition routed_replacement := vector_replacement false.
Definition routed_exits := vector_exits false.

Corollary python_to_linked checker mask depth fails direct :
  adequate (Λ:=stack_language (routed_program depth fails direct)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,[]),linked_table checker mask),None)
    (λ r s, (r = nested_result fails ∧ s.2 = pending r ∧
        stack_graph_exit (stack_semantics (framed_program depth fails PythonCallbacks.all))
          (nest_heap depth) 13 [10;thunk_id depth] tt r tt) ∧
      observation depth fails handles 1 nested_tail [] r s).
Proof. exact (linked_replacement checker mask _ _ _ _ _ _ (framed_safe depth fails PythonCallbacks.all)). Qed.

Definition python_to_table := python_to_linked false.
Definition python_to_vector := python_to_table false.

(* The concrete histories can differ. The helper adds one retired
   allocation for each fallback. Only the result and visible world
   are compared here. *)
Theorem install_mask depth fails direct log :
  fits_vector true depth fails ->
  let p := routed_program depth fails direct in
  let top := Dispatching 13 [10;thunk_id depth] [] in
  ∀ r, (∃ τ, stack_terminates p top (((tt,log),routed_start),None) r ((tt,log),τ)) <->
       (∃ τ, stack_terminates p top (((tt,log),masked_start),None) r ((tt,log),τ)).
Proof.
  intros Hbound p top r.
  have Hroom : fits_vector false depth fails.
  { unfold fits_vector, fits_linked in Hbound |- *. destruct fails; lia. }
  exact (iff_trans (iff_sym (vector_agreement false depth fails direct log Hroom r))
    (vector_agreement true depth fails direct log Hbound r)).
Qed.

(* The read-only checker can leave retired stack identifiers and a
   different class header in the initial heap. Both tables still
   have exactly the same observable exits. *)
Theorem install_checker mask depth fails direct log :
  fits_linked true mask depth fails ->
  let p := routed_program depth fails direct in
  let top := Dispatching 13 [10;thunk_id depth] [] in
  ∀ r, (∃ τ, stack_terminates p top (((tt,log),vector_table mask),None) r ((tt,log),τ)) <->
       (∃ τ, stack_terminates p top (((tt,log),linked_table true mask),None) r ((tt,log),τ)).
Proof.
  intros Hbound p top r.
  have Hroom : fits_vector mask depth fails.
  { unfold fits_vector, fits_linked in Hbound |- *. destruct mask, fails; lia. }
  exact (iff_trans (iff_sym (vector_agreement mask depth fails direct log Hroom r))
    (linked_agreement true mask depth fails direct log Hbound r)).
Qed.

(* Adjacent thunk identifiers have opposite parity. The same chain
   therefore uses direct calls and the slower fallback route. *)
Example alternating_helpers (checker mask fails : bool) r :
  stack_terminates (framed_program 1000 fails PythonCallbacks.all)
    (Dispatching 13 [10;thunk_id 1000] []) (tt,None) r tt <->
  ∃ τ, stack_terminates (routed_program 1000 fails (λ _ x, Nat.even x))
    (Dispatching 13 [10;thunk_id 1000] []) (((tt,[]),linked_table checker mask),None) r ((tt,[]),τ).
Proof. apply linked_exits. by destruct checker, mask, fails; vm_compute. Qed.

Definition alternating_tables := alternating_helpers false.
Definition alternating_exits := alternating_tables false.
