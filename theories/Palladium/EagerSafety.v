From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing
  Result Effects Attributes Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition ExpressionFrame StackWP
  StackGraph StackRuns GetterHeap GetterTyping DoubleRead EagerProgram EagerDispatch
  EagerSchedule EagerResults EagerLink.

Import Eager.
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat)].
Local Notation start read x n make := (Dispatching 24 [read;x;n;make] []).

Definition eager_roots read x n make out := [exit_identity out;24;read;x;n;make].
Definition eager_exit kind read x n make w out (s : access_state * option nat) :=
  let roots := eager_roots read x n make out in
  frame_execution (bodies Reads.Both) (eager_checked kind) [read;x;n;make] w out s.1 ∧
  Schedule.public kind read x n make w = (out,s.1) ∧ s.2 = pending out ∧
  heap_closed (access_heap s.1) ∧
  class_field (access_heap s.1) (λ _, []) 2 read_key = Some (current_field s.1) ∧
  Forall (live (access_heap s.1)) roots ∧
  (s.1 = Replaced ->
    (live (sweep (access_heap s.1) (list_to_set_disj roots)) 14 <->
      exit_identity out = 14 ∨ 14 ∈ [read;x;n;make])).

(* Reuse this observable postcondition with any implementation that
   realizes the same completed calls and retains the argument loans.
   A returned descriptor can be its own last root. Input aliases also
   count, including an alias of a propagated exception. *)
Lemma eager_observe kind read x n make w out t e :
  e = pending out ->
  calls kind 24 [read;x;n;make] w out t ->
  heap_closed (access_heap t) ->
  Forall (live (access_heap t)) (eager_roots read x n make out) ->
  eager_exit kind read x n make w out (t,e).
Proof.
  intros -> Hcall Hclosed Hlive.
  apply eager_guarded in Hcall.
  unfold eager_exit. cbn [fst snd].
  split; first done. split.
  - apply (eager_result kind read x n make w) in Hcall as [-> ->].
    by destruct (Schedule.public _ _ _ _ _ _).
  - do 4 (split; first done). intros ->.
    rewrite descriptor_sweep.
    + rewrite elem_of_list_to_set_disj /eager_roots !elem_of_cons. naive_solver.
    + intros id. rewrite elem_of_list_to_set_disj. by apply Forall_forall.
Qed.

Theorem eager_safe kind read x n make w :
  Forall (live (access_heap w)) [24;read;x;n;make] ->
  let p := stack kind in
  let '(r,t) := Schedule.public kind read x n make w in
  adequate (Λ:=stack_language p) NotStuck (start read x n make) (w,None)
    (eager_exit kind read x n make w) ∧
  stack_terminates p (start read x n make) (w,None) r t.
Proof.
  intros Hlive. have Hrun := eager_result kind read x n make w.
  destruct (Schedule.public _ _ _ _ _ _) as [r t]. split.
  2: { rewrite call_termination. apply (proj2 (eager_guarded kind read x n make w r t)).
       by apply Hrun. }
  have Hgood : adequate (Λ:=stack_language (stack kind)) NotStuck
    (start read x n make) (w,None)
    (λ out s, s.2 = pending out ∧
      stack_graph_exit (semantics kind) access_heap 24 [read;x;n;make] w out s.1).
  { apply (graph_stack_safe (stack kind) (semantics kind) access_heap resources access_extra _ _ _ []).
    - apply access_closed.
    - exact Hlive.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ δ. apply eager_linked. }
  destruct Hgood as [Hdone Hsteps]. constructor; last done.
  intros rest [u err] out Htrace.
  destruct (Hdone rest _ out Htrace) as (He & Hcall & Hclosed & Hroots).
  by apply eager_observe.
Qed.

Example default_escapes :
  stack_terminates (stack Absent) (start 10 2 6 10) (Installed true,None) (Raised 15) Replaced.
Proof. exact (proj2 (eager_safe Absent 10 2 6 10 (Installed true) ltac:(by apply check_roots_exact))). Qed.

Example getter_caught :
  stack_terminates (stack Absent) (start 10 2 6 22) (Installed true,None) (Returned 2) Replaced.
Proof. exact (proj2 (eager_safe Absent 10 2 6 22 (Installed true) ltac:(by apply check_roots_exact))). Qed.

Example getter_propagates :
  stack_terminates (stack Other) (start 10 2 6 22) (Installed true,None) (Raised 7) Replaced.
Proof. exact (proj2 (eager_safe Other 10 2 6 22 (Installed true) ltac:(by apply check_roots_exact))). Qed.
