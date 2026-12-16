From Stdlib Require Import String.
From iris.program_logic Require Import weakestpre adequacy.
From SnakeEyes.Runtime Require Import Objects Result CheckGraph ExceptionStack NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns
  StatementSlots StatementAssign WithTailRuns StatementLink StatementGraph StatementConclusion
  StatementRaise SortServices CatchDecision CatchHeap CatchProgram CatchGuards CatchReady
  NestedCatch NestedCatchWP NestedCatchProgram SuiteSafety AssignProgram AssignTrace.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Lemma write_ready `{!objectsG Σ nat} γ c :
  fixture_ready (Σ:=Σ) γ write_names write_source write_code (write_args c) unlinked.
Proof.
  split; first by apply no_services.
  intros ys e u Hraise. apply (write_throws c) in Hraise as [[= -> [= ->]] ->].
  split; first by apply no_services.
  split; first by intros; apply guard_ready.
  split; last done. intros v Htest.
  apply (target_exact_for write_names (write_args c)
    "echo" "first" 8 31 eq_refl eq_refl) in Htest as [_ ->].
  split.
  - split; first by apply no_services. intros z t _.
    split; first by apply no_services. intros y m _.
    split; [by apply no_services|by intros; apply no_services].
  - intros zs e t Hrun. apply (save_result c) in Hrun as [[= -> He] ->].
    have E : e = 17 by destruct c as [[] catches alias]; inversion He. subst e.
    split; first by apply no_services.
    split; first by intros x w _; split; [done|intros _; exists 16,w].
    split; [by intros; apply no_services|done].
Qed.

Local Notation job c := (write_program (write_args c)).
Local Notation fixed := (fixed_slots write_identity catch_table).
Local Notation machine c := (sequential_language (job_machine (job c))).

Theorem write_finishes c out σ :
  job_finishes (job c) (unlinked,None) out σ <->
    out = write_result c ∧ σ = (write_after c,local_pending out).
Proof.
  exact (fixture_finishes write_names write_source write_code (write_args c)
    _ _ _ write_checked (write_exact c) out σ).
Qed.

Theorem write_verified c :
  job_finishes (job c) (unlinked,None) (write_result c)
    (write_after c,local_pending (write_result c)) ∧
  adequate (Λ:=machine c) NotStuck (job_start (job c)) (unlinked,None)
    (statement_observation catch_scope catch_heap [] fixed (write_result c) (write_after c)).
Proof.
  split; first by apply write_finishes.
  refine (fixture_safe write_names write_source write_code (write_args c)
    _ _ _ write_checked (write_exact c) write_identity _ (λ γ,write_ready γ c)).
  apply check_roots_exact. by destruct c as [[] [] []]; vm_compute.
Qed.

(* Any surviving slot before current keeps its value. In particular
   this statement describes even an unhandled exception after use.
   Neither the fresh temporary nor the exception local survives. *)
Corollary write_commit c ys r t pending :
  job_finishes (job c) (unlinked,None) (ys,r) (t,pending) ->
  ys = <[6:=transformed c]> (write_args c) ∧
  ys !! 6 = Some (transformed c) ∧
  match r with
  | Returned x => pending = None ∧ x = transformed c
  | Raised e => pending = Some 17 ∧ e = 17 ∧ context_of t e = Some 13
  end.
Proof.
  intros H. apply write_finishes in H as [[= -> ->] [= -> ->]].
  split; first done. split; first done. by destruct c as [[] [] []].
Qed.
