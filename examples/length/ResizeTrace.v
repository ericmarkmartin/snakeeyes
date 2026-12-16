From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Effects EffectTrace Length Truth Condition GuardedAppend GraphCollection GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth FallibleAppend.
From SnakeEyes.Palladium Require Import Language TruthTest TruthPriority Select.
From SnakeEyes.Examples.Length Require Import AppendLength ConditionTrace.
Local Open Scope Z_scope.

Local Notation maximum := (max_int ssize_t).
Section Trace.
  Context `{Countable Id} {F : Type}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Local Notation state := (queue_state Id).
  Variable failure : state -> Id -> Prop.
  Variable enabled : state -> Id -> bool.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
  Local Notation sq := (FallibleAppend.callbacks failure cfg profile maximum report_seven).
  Local Notation mp := (AppendLength.mapping cfg maximum).
  Local Notation valid := SignedScript.available.
  Local Notation slots := (AppendTruth.slots cfg profile maximum report_seven enabled).
  Local Notation test := (GraphTruth.predicate (FallibleAppend.respond failure false)).
  Local Notation measure := (GraphTruth.measure cfg maximum sq valid mp).
  Local Notation lookup := (GraphSize.lookup cfg maximum sq valid ObjectSize).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mp).

  Definition model := RuntimeModel maximum lookup (unavailable cfg ObjectSize)
    invoke callback payload exception.
  Definition question := ask_truth slots test measure.

  Variable w : state.
  Variable x : Id.
  Variable h : sequence_header Id.
  Variable xs : list Id.
  Hypothesis row : subclass cfg w x h xs.
  Local Notation n := (Z.of_nat (length xs)).
  Local Notation action := (FallibleAppend.guard failure cfg profile maximum report_seven enabled).
  Local Notation predicate := (FallibleAppend.test failure cfg profile maximum report_seven enabled).
  Local Notation traced := (guard_trace model question x w).

  (* If the append fails while computing truth, the condition stops
     after one transition. A successful status instead means false. *)
  Lemma status_trace k out after :
    enabled w x = true ->
    (traced k out after <-> reply failure 0 w x h xs out after /\
      k = match out with Returned _ => 2%nat | Raised _ => 1%nat end).
  Proof.
    intros Hb.
    have Hanswer := status failure cfg profile maximum report_seven enabled w x h xs.
    rewrite /guard_trace guarded_length_run. split.
    - intros (r & mid & Htest & Hnext).
      apply (Hanswer _ _ row Hb) in Htest.
      destruct Htest as [[-> ->]|(e & -> & He & ->)].
      + destruct Hnext as (-> & -> & ->). split; last done. by left.
      + destruct Hnext as (-> & -> & ->). split; last done. right. by exists e.
    - intros [Hreply ->]. destruct Hreply as [[-> ->]|(e & -> & He & ->)].
      + exists (Returned false), (edit w x h (xs ++ [x])). split; last done.
        apply (Hanswer _ _ row Hb). by left.
      + exists (Raised e),w. split; last done.
        apply (Hanswer _ _ row Hb). right. by exists e.
  Qed.

  (* If the inherited nonempty mapping supplies truth, failure comes
     from the subsequent size operation. The first step still took place. *)
  Lemma mapping_trace k out after :
    enabled w x = false -> 0 < n <= maximum ->
    (traced k out after <-> reply failure 7 w x h xs out after /\ k = 2%nat).
  Proof.
    intros Hb Hfit.
    have Hask := inherited failure cfg profile maximum report_seven enabled w x h xs row Hb
      (proj2 Hfit).
    have Hnz : negb (Nat.eqb (length xs) 0) = true by destruct (length xs); [lia|done].
    rewrite Hnz in Hask.
    rewrite (guard_known model question x w _ _ _ _ _ Hask).
    change (action x w out after /\ k = 2%nat <-> reply failure 7 w x h xs out after /\ k = 2%nat).
    by rewrite (taken_guard _ _ _ _ _ _ _ _ _ _ _ _ row Hb Hfit).
  Qed.

  Lemma selection_trace how y k out after :
    enabled w x = true ->
    (operand_trace model question tt how x y w k out after <->
      reply failure (pick how x y false) w x h xs out after /\ k = select_cost out).
  Proof.
    intros Hb. rewrite operand_steps.
    change (operand predicate how x y w out after /\ k = select_cost out <->
      reply failure (pick how x y false) w x h xs out after /\ k = select_cost out).
    by rewrite (select_status _ _ _ _ _ _ _ _ _ _ _ _ _ _ row Hb).
  Qed.
End Trace.
