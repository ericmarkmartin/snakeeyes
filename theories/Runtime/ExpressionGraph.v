From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph GraphCoverage
  ReplyRoots CompilerScene ExpressionTrace.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Runtime.EvalScene.
Import ListNotations.

(* The one-shot graph reserves the possible records up front. Their
   edges describe the return boundary. No collection runs in the
   middle of compilation or frame activation. *)
Definition traceback_id := 24.
Definition frame_id := 25.
Definition record xs := ObjectRecord 0 Ordinary ∅ xs.
Definition code_record := record [path_id].
Definition error_record := record [traceback_id].
Definition traceback_record := record [frame_id].
Definition frame_record := record [code_id;EvalScene.global_id].
Definition pool : object_heap nat :=
  <[code_id := Some code_record]>
  (<[EvalScene.body_error := Some error_record]>
  (<[traceback_id := Some traceback_record]>
  (<[frame_id := Some frame_record]> EvalScene.pool))).

Lemma closed_pool : heap_closed pool.
Proof. apply check_closed_exact. by vm_compute. Qed.
Lemma globals_live : live pool EvalScene.global_id.
Proof. apply check_live_exact. by vm_compute. Qed.
Lemma compiler_live : ∀ x,live CacheScene.pool x -> live pool x.
Proof. apply check_coverage_exact. by vm_compute. Qed.
Lemma evaluator_live : ∀ x,live EvalScene.pool x -> live pool x.
Proof. apply check_coverage_exact. by vm_compute. Qed.

Definition base : gmultiset nat := {[+ EvalScene.global_id +]}.
Definition active k := reply_roots base (outcome k).
Definition held k := sweep pool (active k).
Definition initial_dead k := candidates pool (active k).
Definition released k := sweep (held k) base.
Definition later k := candidates (held k) base.

Lemma balanced k : active k ∖ {[+ reply_id (outcome k) +]} = base.
Proof. exact (restored base (outcome k)). Qed.

Lemma live_reply k : live (held k) (reply_id (outcome k)).
Proof. destruct k; apply check_live_exact; by vm_compute. Qed.

(* Both the code object and the decoded filename can survive their
   temporary drops. A pending error reaches the code through two more
   records. The original globals is shared with the retained frame. *)
Theorem direct :
  live (held SameCode) code_id ∧ live (held SameCode) path_id ∧
  later SameCode !! code_id = Some code_record ∧ later SameCode !! path_id = Some (record []).
Proof. repeat split; try apply check_live_exact; by vm_compute. Qed.

Theorem via_traceback :
  live (held BodyError) EvalScene.body_error ∧ live (held BodyError) traceback_id ∧
  live (held BodyError) frame_id ∧ live (held BodyError) code_id ∧ live (held BodyError) path_id ∧
  later BodyError !! EvalScene.body_error = Some error_record ∧
  later BodyError !! traceback_id = Some traceback_record ∧
  later BodyError !! frame_id = Some frame_record ∧
  later BodyError !! code_id = Some code_record ∧ later BodyError !! path_id = Some (record []).
Proof. repeat split; try apply check_live_exact; by vm_compute. Qed.

Theorem replacement :
  initial_dead Injected !! EvalScene.replacement = Some (record []) ∧
  initial_dead Injected !! code_id = Some code_record ∧
  later Injected !! EvalScene.new_marker = Some (record []).
Proof. by vm_compute. Qed.

Theorem globals_survive k : live (released k) EvalScene.global_id.
Proof. destruct k; apply check_live_exact; by vm_compute. Qed.

Theorem alias : active SameGlobals = base ⊎ base ∧ later SameGlobals = ∅.
Proof. by vm_compute. Qed.
