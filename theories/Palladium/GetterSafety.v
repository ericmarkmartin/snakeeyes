From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing
  Result Effects Attributes Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackGraph StackRuns
  GetterHeap GetterProgram GetterOutcome GetterTyping GetterLink.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat)].
Local Notation start f xs := (Dispatching f xs []).
Local Notation machine := (stack_language access_stack).

Theorem access_safe f xs w :
  Forall (live (access_heap w)) (f :: xs) ->
  adequate (Λ:=machine) NotStuck (start f xs) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit access_semantics access_heap f xs w out σ.1).
Proof.
  intros Hlive.
  apply (graph_stack_safe access_stack access_semantics access_heap resources access_extra _ _ _ []).
  - apply access_closed.
  - exact Hlive.
  - by iIntros (γ) "H _ _"; iFrame.
  - intros Hinv γ δ. apply linked_access.
Qed.

Definition retained_after fn out : gmultiset nat :=
  list_to_set_disj [exit_identity out;fn;2].

Lemma sweep_reader fn out :
  fn ≠ 14 ->
  Forall (live (access_heap Replaced)) [exit_identity out;fn;2] ->
  (live (sweep (access_heap Replaced) (retained_after fn out)) 14 <-> exit_identity out = 14).
Proof.
  intros Hfn Hall. rewrite descriptor_sweep.
  - rewrite /retained_after elem_of_list_to_set_disj !elem_of_cons elem_of_nil. naive_solver.
  - intros x. rewrite /retained_after elem_of_list_to_set_disj. by apply Forall_forall.
Qed.

(* No external reserve holds descriptor 14. After one ordinary call,
   that descriptor survives tracing through the result alone. After
   an error or a second successful read, it is collectible. *)
Theorem reader_safe again w :
  let answer := read_outcome again w in
  let fn := reader again in
  adequate (Λ:=machine) NotStuck (start fn [2]) (w,None)
    (λ out σ, out = answer ∧ σ = (Replaced,pending out) ∧
      heap_closed (access_heap σ.1) ∧
      class_field (access_heap σ.1) (λ _, []) 2 read_key = Some 11 ∧
      Forall (live (access_heap σ.1)) [exit_identity out;fn;2] ∧
      (live (sweep (access_heap σ.1) (retained_after fn out)) 14 <->
        again = false ∧ w = Installed false)) ∧
  stack_terminates access_stack (start fn [2]) (w,None) answer Replaced.
Proof.
  intros answer fn. split; last by rewrite call_termination; apply (access_outcome again w).
  have Hl : Forall (live (access_heap w)) [fn;2] by apply check_roots_exact; destruct again.
  destruct (access_safe fn [2] w Hl) as [Hdone Hsteps]. constructor; last done.
  intros rest [u e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hrun' & Hclosed & Hlive).
  cbn [fst snd] in He,Hrun',Hclosed,Hlive.
  apply (access_outcome again w) in Hrun' as [-> ->]. subst e.
  split; first done. split; first done. split; first done. split; first done.
  split; first done.
  have Hfn : fn ≠ 14 by destruct again. rewrite (sweep_reader fn _ Hfn Hlive).
  clear - w again. destruct w as [[|]|], again; cbn; naive_solver.
Qed.

Example first_read :
  stack_terminates access_stack (start 10 [2]) (Installed false,None) (Returned 14) Replaced.
Proof. exact (proj2 (reader_safe false (Installed false))). Qed.

Example second_read :
  stack_terminates access_stack (start 24 [2]) (Installed false,None) (Returned 13) Replaced.
Proof. exact (proj2 (reader_safe true (Installed false))). Qed.

Example getter_raises again :
  stack_terminates access_stack (start (reader again) [2]) (Installed true,None) (Raised 7) Replaced.
Proof. exact (proj2 (reader_safe again (Installed true))). Qed.
