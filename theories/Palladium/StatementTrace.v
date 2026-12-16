From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionExact StatementSlots WithSource WithTail Statements StatementRecovery StatementFinally.

(* [effect_at] with an arbitrary result type, including updated
   local slots on return and on exception. *)
Definition transition_at {W A} (step : W -> A -> W -> Prop) w answer after :=
  ∀ r t, step w r t <-> r = answer ∧ t = after.

Section Return.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.

  Lemma object_expression_at (names : list Name) expr xs w result u :
    expression_at api table (zip names (body_inputs xs)) expr w
      (tagged_exit ObjectValue result) u ->
    effect_at (statement_expression api table names (Expr.Return expr) xs) w result u.
  Proof.
    intros H out t. rewrite /statement_expression /object_expression /evaluate_return H.
    destruct result,out; cbn; naive_solver.
  Qed.

  Lemma finished_at (names : list Name) expr xs w result u :
    expression_at api table (zip names (body_inputs xs)) expr w
      (tagged_exit ObjectValue result) u ->
    transition_at (end_action (statement_expression api table names (Expr.Return expr)) xs)
      w (xs,result) u.
  Proof.
    intros H [ys out] t.
    change (ys = xs ∧ statement_expression api table names (Expr.Return expr) xs w out t <->
      (ys,out) = (xs,result) ∧ t = u).
    rewrite (object_expression_at _ _ _ _ _ _ H). naive_solver.
  Qed.
End Return.

Section Scope.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable body next : local_effect W Id A E.
  Variable old : option nat.
  Variable header : effect W Id E.
  Variable xs : list Id.
  Local Notation opening := (chain header (enter_context model)).
  Local Notation scoped := (scoped_statement model body next old header xs).

  Lemma scope_failure_at w err u :
    effect_at opening w (Raised err) u ->
    transition_at scoped w (xs,Raised err) u.
  Proof.
    intros He out t. split.
    - intros (answer & mid & Hentry & Hrest). by apply He in Hentry as [-> ->].
    - intros Hrest. exists (Raised err),u. split; last done. by apply He.
  Qed.

  Lemma scope_completed_at w saved v u ys reason mid result ready current t :
    effect_at opening w (Returned (saved,v)) u ->
    transition_at (body (v::xs)) u (ys,reason) mid ->
    effect_at (leave_context model saved reason) mid result ready ->
    transition_at (after_leave next ys result) ready current t ->
    transition_at scoped w (close_slots old current) t.
  Proof.
    intros Hentry Hbody Hexit Hnext out after. split.
    - intros (a & z & Ha & Hrest). apply Hentry in Ha as [-> ->].
      destruct Hrest as (values & r & n & final & state & value & Hb & Hl & Hn & ->).
      apply Hbody in Hb as [[= -> ->] ->]. apply Hexit in Hl as [-> ->].
      by apply Hnext in Hn as [-> ->].
    - intros [-> ->]. exists (Returned (saved,v)),u. split; first by apply Hentry.
      exists ys,reason,mid,result,ready,current.
      split; first by apply Hbody. split; first by apply Hexit.
      split; last done. by apply Hnext.
  Qed.
End Scope.

Section Attempt.
  Context {W Id A E : Type}.
  Variable body : local_effect W Id A E.
  Variable handler : E -> local_effect W Id A E.

  Lemma returned_at xs w ys v u :
    transition_at (body xs) w (ys,Returned v) u ->
    transition_at (attempt body handler xs) w (ys,Returned v) u.
  Proof.
    intros Hb out t. split.
    - intros (zs & r & mid & H & Hrest). by apply Hb in H as [[= -> ->] ->].
    - intros Hr. exists ys,(Returned v),u. split; last done. by apply Hb.
  Qed.

  Lemma recovered_at xs w ys e u answer after :
    transition_at (body xs) w (ys,Raised e) u ->
    transition_at (handler e ys) u answer after ->
    transition_at (attempt body handler xs) w answer after.
  Proof.
    intros Hb Hh out t. split.
    - intros (zs & r & mid & H & Hrest). apply Hb in H as [[= -> ->] ->].
      by apply Hh.
    - intros Hr. exists ys,(Raised e),u. split; [by apply Hb|by apply Hh].
  Qed.
End Attempt.

Lemma finally_at {W Id A E} mode (body : local_effect W Id A E)
    (cleanup : api_result A E -> local_effect W Id A E)
    xs w ys prior mid current t :
  transition_at (body xs) w (ys,prior) mid ->
  transition_at (cleanup prior ys) mid current t ->
  transition_at (guaranteed mode body cleanup xs) w (final_slots mode prior current) t.
Proof.
  intros Hb Hc out u. split.
  - intros (zs & r & v & a & Hwork & Hend & ->). apply Hb in Hwork as [[= -> ->] ->].
    by apply Hc in Hend as [-> ->].
  - intros [-> ->]. exists ys,prior,mid,current.
    split; first by apply Hb. split; last done. by apply Hc.
Qed.
