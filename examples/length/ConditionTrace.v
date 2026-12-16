From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Condition.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Decision DecisionTrace ReturnObject TruthTest
  TruthPriority MeasuredUpdate Select.

(* Step counts are Palladium transitions. The callbacks are arbitrary
   relations, including callbacks that change the world and raise. *)
Definition guard_steps {Id} (r : api_result bool Id) :=
  match r with Returned _ => 2 | Raised _ => 1 end.

Definition select_cost {Id} (r : api_result Id Id) :=
  match r with Returned _ => 3 | Raised _ => 1 end.

Definition connective (second_on_true : bool) := if second_on_true then AndThen else OrElse.

Section Guard.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : unit -> runtime_action W Id bool.
  Variable x : Id.
  Variable w : W.
  Local Notation guard := (guarded (ask tt) (size_action m) x w).

  Definition guard_trace k out after :=
    decision_run m ask (enter [x] [] guarded_length) (w,None)
      k out (after,pending_error out).

  (* Erasing the step count gives exactly the relational service. *)
  Lemma guard_exists out after :
    (exists k, guard_trace k out after) <-> guard out after.
  Proof.
    rewrite guarded_exact. split.
    - intros (k & Hrun). apply guarded_length_run in Hrun as (r & mid & Hask & Hexit).
      exists r,mid. split; first done. destruct r as [[|]|e]; by apply Hexit.
    - intros (r & mid & Hask & Hnext). exists (guard_steps r).
      apply guarded_length_run. exists r,mid. split; first done.
      destruct r as [[|]|e]; by split.
  Qed.

  Lemma guard_known r mid k out after :
    effect_at (ask tt x) w r mid ->
    (guard_trace k out after <-> guard out after /\ k = guard_steps r).
  Proof.
    intros Htest. rewrite /guard_trace guarded_length_run guarded_exact. split.
    - intros (a & u & Ha & Hnext).
      destruct (proj1 (Htest _ _) Ha) as [-> ->]. split.
      + exists r,mid. split; first done. destruct r as [[|]|e]; by apply Hnext.
      + destruct r as [[|]|e]; by apply Hnext.
    - intros [(a & u & Ha & Hnext) ->].
      destruct (proj1 (Htest _ _) Ha) as [-> ->]. exists r,mid. split; first done.
      destruct r as [[|]|e]; by split.
  Qed.

  Lemma guard_exact r mid answer last k out after :
    effect_at (ask tt x) w r mid ->
    effect_at (guarded (ask tt) (size_action m) x) w answer last ->
    (guard_trace k out after <-> (out = answer /\ after = last) /\ k = guard_steps r).
  Proof. intros Htest Hguard. by rewrite (guard_known _ _ _ _ _ Htest) Hguard. Qed.
End Guard.

Section Operand.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable label : Label.
  Variable how : bool.
  Variable x y : Id.
  Variable w : W.

  Definition operand_trace k out after :=
    selected_run m ask [y;x] (short_circuit (connective how) label) w k out after.

  Lemma same_result r :
    operand_result (connective how) x y r = chosen how x y r.
  Proof. by destruct r as [[|]|e], how. Qed.

  Lemma same_cost r :
    select_cost (chosen how x y r) = select_steps r.
  Proof. by destruct r. Qed.

  (* Success requires the return step. An exception stops before
     publishing either object, even when both operands are aliases. *)
  Lemma operand_steps k out after :
    operand_trace k out after <->
      operand (ask label) how x y w out after /\ k = select_cost out.
  Proof.
    rewrite /operand_trace short_circuit_exact operand_exact. split.
    - intros (r & Ha & -> & ->). rewrite same_result same_cost.
      split; last done. by exists r.
    - intros [(r & Ha & ->) ->]. exists r. rewrite same_result same_cost. done.
  Qed.

  Lemma operand_known r after :
    ask label x w r after ->
    operand_trace (select_steps r) (chosen how x y r) after.
  Proof.
    intros Hr. apply operand_steps. rewrite same_cost operand_exact.
    split; last done. by exists r.
  Qed.

  Lemma operand_exact_at r last k out after :
    effect_at (ask label x) w r last ->
    (operand_trace k out after <->
      (out = chosen how x y r /\ after = last) /\ k = select_steps r).
  Proof.
    intros Htest. rewrite operand_steps (operand_at _ how _ y _ _ _ Htest).
    split; intros [[-> ->] ->]; by rewrite same_cost.
  Qed.
End Operand.
