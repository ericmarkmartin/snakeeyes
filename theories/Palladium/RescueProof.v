From iris.program_logic Require Import weakestpre adequacy.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  GetterHeap ManagerHeap ManagerMethod StatementGraph StatementLink StatementConclusion
  WithTailRuns ShadowProgram ShadowProof RescueProgram RescueResult.

Local Open Scope nat_scope.
Local Notation program f r := (rescue_job f r).
Local Notation machine f r := (sequential_language (job_machine (program f r))).
Local Notation start f r := (job_start (program f r)).
Local Notation fixed := (fixed_slots rescue_identity shadow_table).

Definition rescue_observation fails reject w :=
  statement_observation outer_scope manager_heap [] fixed (rescue_result fails reject w) Replaced.

Theorem rescue_finishes fails reject w out σ :
  job_finishes (program fails reject) (w,None) out σ <->
    out = rescue_result fails reject w ∧ σ = (Replaced,local_pending out).
Proof.
  apply (shadow_run fails rescue_names rescue_source rescue_code (rescue_args reject) w
    (rescue_result fails reject w) checked_rescue (rescue_exact fails reject w)).
Qed.

Theorem rescue_verified fails reject w :
  job_finishes (program fails reject) (w,None) (rescue_result fails reject w)
    (Replaced,local_pending (rescue_result fails reject w)) ∧
  adequate (Λ:=machine fails reject) NotStuck (start fails reject) (w,None)
    (rescue_observation fails reject w).
Proof.
  split; first by apply rescue_finishes.
  apply (shadow_safety fails rescue_names rescue_source rescue_code (rescue_args reject) w
    (rescue_result fails reject w) checked_rescue (rescue_exact fails reject w)
    rescue_identity rescue_sites).
  apply check_roots_exact. by destruct w,reject; vm_compute.
Qed.

(* A return can alias the caught object and x. The enclosing stack
   already contains another slot for this identity. *)
Example returned_caught :
  job_finishes (program true false) (Replaced,None)
    ([2;13;8;8],Returned 13) (Replaced,None).
Proof. by apply rescue_finishes. Qed.

(* The new exception aliases the visible outer handler. Its pending
   root coexists with that handler's root after the pop. *)
Example raised_in_handler :
  visible_handler outer_scope = Some 17 ∧ visible_handler body_scope = Some 13 ∧
  job_finishes (program false true) (Replaced,None)
    ([2;6;8;14],Raised 17) (Replaced,Some 17).
Proof. repeat split; try done. by apply rescue_finishes. Qed.

(* Even a retry which would raise cannot run on normal return. *)
Example skipped_handler :
  job_finishes (program false true) (Installed false,None)
    ([2;2;8;14],Returned 2) (Replaced,None).
Proof. by apply rescue_finishes. Qed.
