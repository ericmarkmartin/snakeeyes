From iris.program_logic Require Import weakestpre adequacy.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  GetterHeap ManagerHeap ManagerMethod StatementGraph StatementLink StatementConclusion
  WithTailRuns ShadowProgram ShadowProof RescueProgram FinallyProgram FinallyResult.

Local Open Scope nat_scope.
Local Notation program k f r := (final_job k f r).
Local Notation machine k f r := (sequential_language (job_machine (program k f r))).
Local Notation start k f r := (job_start (program k f r)).

Definition final_observation form fails reject w :=
  statement_observation outer_scope manager_heap [] (fixed_slots (final_identity form) shadow_table)
    (final_result form fails reject w) Replaced.

Theorem final_finishes form fails reject w out σ :
  job_finishes (program form fails reject) (w,None) out σ <->
    out = final_result form fails reject w ∧ σ = (Replaced,local_pending out).
Proof.
  apply (shadow_run fails rescue_names (final_source form) (final_code form) (rescue_args reject)
    w (final_result form fails reject w) (checked_final form) (final_exact form fails reject w)).
Qed.

Theorem final_verified form fails reject w :
  job_finishes (program form fails reject) (w,None) (final_result form fails reject w)
    (Replaced,local_pending (final_result form fails reject w)) ∧
  adequate (Λ:=machine form fails reject) NotStuck (start form fails reject) (w,None)
    (final_observation form fails reject w).
Proof.
  split; first by apply final_finishes.
  apply (shadow_safety fails rescue_names (final_source form) (final_code form) (rescue_args reject)
    w (final_result form fails reject w) (checked_final form) (final_exact form fails reject w)
    (final_identity form) (final_sites form)).
  apply check_roots_exact. by destruct form,w,reject; vm_compute.
Qed.

(* Both calls return the manager. Only the first result is retained. *)
Example discard_alias :
  job_finishes (program DiscardAnswer false false) (Installed false,None)
    ([2;2;8;8],Returned 2) (Replaced,None).
Proof. by apply final_finishes. Qed.

(* The cleanup returns the same object as the suspended exception.
   Discarding this result restores the earlier pending exception. *)
Example discard_then_raise :
  job_finishes (program DiscardAnswer true false) (Replaced,None)
    ([2;13;8;8],Raised 13) (Replaced,Some 13).
Proof. by apply final_finishes. Qed.

Example returning_cleanup :
  job_finishes (program ReturnInstead true false) (Replaced,None)
    ([2;13;8;8],Returned 8) (Replaced,None).
Proof. by apply final_finishes. Qed.

(* Callee 14 selects exception 17 while handling 13. The inner
   handler can catch 17 and return 13 with the indicator clear. *)
Example replacement_escapes :
  job_finishes (program DiscardAnswer true true) (Replaced,None)
    ([2;13;8;14],Raised 17) (Replaced,Some 17).
Proof. by apply final_finishes. Qed.

Example replacement_handled :
  job_finishes (program RecoverAgain true true) (Replaced,None)
    ([2;13;8;14],Returned 13) (Replaced,None).
Proof. by apply final_finishes. Qed.
