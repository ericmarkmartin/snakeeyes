From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine
  ExpressionEval ExpressionEffects ExpressionObservations Block Flow FlowRuns
  StatementCheck StatementSlots StatementAssign Statements NestedCatch StoredRelease StoredExecution
  GetterHeap GetterProgram GetterOutcome OperandProgram OperandOutcome OperandPreview OperandLayout.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Local Notation mask := (tagged_exit (Id:=nat) ObjectValue).
Local Notation table := sample_pool.
Local Notation names := twice_names.
Local Notation rhs := (Expr.Return outer_call).
Local Notation run := (statement_expression operand_source_api table names rhs).

Local Lemma sample_checked : object_code table names rhs = Some sample_surface.
Proof. by vm_compute. Qed.

Lemma sample_action abort w :
  effect_at (run (sample_args abort)) w (sample_result abort w) Replaced.
Proof.
  intros r t. rewrite -(source_sample abort w).
  have Hvalid : is_Some (lower_routine sample_source (sample_args abort)).
  { by exists (ExitRoute sample_surface). }
  rewrite /flow_execution. split.
  - intros H. split; first done.
    change (evaluate_return operand_source_api table (zip names (body_inputs (sample_args abort)))
      Possible rhs w (λ v u, v = mask r ∧ u = t)).
    apply (checked_possible operand_source_api table names rhs (sample_args abort) sample_surface eq_refl sample_checked).
    by exists r,t.
  - intros [_ H].
    change (evaluate_return operand_source_api table (zip names (body_inputs (sample_args abort)))
      Possible rhs w (λ v u, v = mask r ∧ u = t)) in H.
    apply (checked_possible operand_source_api table names rhs (sample_args abort) sample_surface eq_refl sample_checked) in H as (y & u & Hy & Heq & ->).
    by destruct y,r; try discriminate; injection Heq as <-.
Qed.

Local Definition once abort := (evaluate_return operand_source_api table
  (zip names (body_inputs (sample_args abort))) Possible rhs).

Lemma once_possible abort w post :
  once abort w post <-> post (mask (sample_result abort w)) Replaced.
Proof.
  rewrite /once (checked_possible operand_source_api table names rhs (sample_args abort) sample_surface eq_refl sample_checked). split.
  - intros (v & u & H & Hpost). by apply (sample_action abort w) in H as [-> ->].
  - intros H. exists (sample_result abort w),Replaced. split; last done.
    by apply sample_action.
Qed.

(* In the original block the bindings remain until return. The unused
   names do not shadow pick, obj or use. *)
Definition twice_result (abort : bool) w :=
  match sample_result abort w with Returned _ => Returned 2 | Raised e => Raised e end.

Theorem lexical_twice abort w post :
  evaluate_block operand_source_api Possible twice (sample_args abort) w post <->
    post (mask (twice_result abort w)) Replaced.
Proof.
  let done_read := constr:(λ (r : expression_result nat) t, match r with
    | Raised e => post (Raised e) t
    | Returned _ => observe_effect Possible (succeed (ObjectValue 2)) t
        (λ v, post (Returned v)) (λ e, post (Raised e))
    end) in
  change (once abort w (λ r u, match r with
    | Raised e => post (Raised e) u
    | Returned _ => once abort u done_read
    end) <-> post (mask (twice_result abort w)) Replaced).
  rewrite once_possible. destruct w as [[|]|], abort; try done.
  all: cbn [tagged_exit sample_result read_outcome]; rewrite once_possible;
    cbn [tagged_exit sample_result read_outcome]; by rewrite observe_success.
Qed.

(* A modeled last-owner callback can restore the descriptor with
   a failing getter. No callback is possible when the caller holds
   another root for the released descriptor. *)
Definition restore_getter (pins : list nat) : release_action access_state nat :=
  λ dropped _ w t, t =
    if bool_decide (14 ∈ dropped ∧ 14 ∉ pins) then Installed true else w.

Lemma restore_quiet pins : silent_for pins (restore_getter pins).
Proof.
  intros dropped e w Hcover u. unfold restore_getter. case_bool_decide as Hd; last done.
  by destruct Hd as [Hd Hn]; exfalso; apply Hn, Hcover.
Qed.

Definition active_sample : handler_stack nat := Handlers None [].
Definition twice_run pins := block_releases twice_api active_sample twice discard_both
  (restore_getter pins) (sample_args false) (Installed false).

Theorem early_drop_raises :
  twice_run [13] (sample_args false,Raised 7) Replaced ∧
  ¬ evaluate_block operand_source_api Possible twice (sample_args false) (Installed false)
      (λ r _, r = Raised 7).
Proof.
  split; last by rewrite lexical_twice.
  have Hfirst : run (sample_args false) (Installed false) (Returned 14) Replaced
    by apply sample_action.
  have Hsecond : run (sample_args false) (Installed true) (Raised 7) Replaced
    by apply sample_action.
  exists (Returned 14),Replaced. split; first done.
  exists (Installed true),(sample_args false,Raised 7),Replaced.
  split; first by vm_compute. split; last by vm_compute.
  by exists (Raised 7),Replaced.
Qed.

Theorem both_retained :
  twice_run [14;13] (sample_args false,Returned 2) Replaced ∧
  evaluate_block operand_source_api Possible twice (sample_args false) (Installed false)
    (λ r t, r = Returned (ObjectValue 2) ∧ t = Replaced).
Proof.
  split; last by rewrite lexical_twice.
  have Hfirst : run (sample_args false) (Installed false) (Returned 14) Replaced
    by apply sample_action.
  have Hsecond : run (sample_args false) Replaced (Returned 13) Replaced
    by apply sample_action.
  exists (Returned 14),Replaced. split; first done.
  exists Replaced,(sample_args false,Returned 2),Replaced.
  split; first by vm_compute. split; last by vm_compute.
  exists (Returned 13),Replaced. split; first done.
  exists Replaced,(sample_args false,Returned 2),Replaced.
  split; first by vm_compute. split; last by vm_compute.
  split; first done. by exists (Returned (ObjectValue 2)),Replaced.
Qed.
