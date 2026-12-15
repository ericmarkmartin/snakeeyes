From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Named Examples FrameLink FrameSafety
  FrameExamples NamedFrames ListEdits ListPop PopExamples RelativeIndex RelativePop RelativeExamples
  MeasuredUpdate PopTrace PopBootstrap PopObserved PopSafety.

Local Open Scope string_scope.

(* The same named program pops the last item and measures it in a
   fresh caller scope. The callee never sees a literal payload size. *)
Definition last_length := apply_named [("xs",3)] (pop_program (-1)) "result" (NReturnLength "result").
Definition nested_header := SequenceHeader 1 ∅ [].
Definition rows_before y := [4;6;y].
Definition rows_after := [4;6].
Definition nested_heap y : object_heap nat :=
  <[7 := Some (sequence_record nested_header (Published ListPayload [4]))]>
    (pop_heap (rows_before y)).
Definition initial_nested methods y :=
  nested_start (nested_heap y) methods 3 y receiver_header nested_header (rows_before y) [4].
Local Notation active fail := (relative_model 100%Z 5 fail).
Local Notation start methods y := (initial_nested methods y).
Local Notation rows y w xs := (measured_rows 3 y receiver_header nested_header [4] w xs).
Local Notation selected methods y :=
  (delivered_length 100%Z 5 3 y receiver_header nested_header [4] methods rows_after).

Definition follows_result fail methods y expected :=
  adequate (Λ := named_linked_machine (Name := string) (active fail)) NotStuck last_length
    (inl ((start methods y,None),None))
    (caller_exit objects (λ out σ,
      (out = expected ∧ rows y σ.1 rows_after) ∨
      (fail = true ∧ out = Raised 5 ∧ rows y σ.1 (rows_before y)))).

Lemma prove_measure fail methods y expected :
  y = 3 ∨ y = 7 -> selected methods y = expected ->
  follows_result fail methods y expected.
Proof.
  intros Hcase <-.
  eapply lift_frames with (c := relative_pop (-1)) (k := ReturnLength 0); [done|done|].
  eapply linked_observation.
  - apply (measured_pop_safe (nested_heap y) methods 3 y receiver_header nested_header
      (rows_before y) [4] 100%Z 5 fail (-1) frame_exampleΣ).
    + apply check_closed_exact. by destruct Hcase as [-> | ->].
    + done.
    + intros Hne. destruct Hcase as [-> | ->]; done.
    + apply check_live_exact. by destruct Hcase as [-> | ->].
    + done.
  - by intros k out w Hrun [_ [Hresult _]].
Qed.

Definition two_classes source target : gmap nat length_slot := {[2 := source; 1 := target]}.
Local Notation stored := (two_classes StoredLength StoredLength).

Example self_has_two : follows_result false stored 3 (Returned 2%Z).
Proof. by apply prove_measure; first left. Qed.

Example nested_has_one : follows_result false stored 7 (Returned 1%Z).
Proof. by apply prove_measure; first right. Qed.

Example self_override :
  follows_result false (two_classes (Override 7) StoredLength) 3 (Returned 7%Z).
Proof. by apply prove_measure; first left. Qed.

Example nested_override :
  follows_result false (two_classes (Override 7) (Override 9)) 7 (Returned 9%Z).
Proof. by apply prove_measure; first right. Qed.

(* A failed second operation preserves the committed deletion. *)
Example no_length_after_pop :
  follows_result false {[2 := StoredLength]} 7 (Raised 5).
Proof. by apply prove_measure; first right. Qed.

(* The same pending error may denote either rollback or a later length
   overflow. Their different payloads and counts distinguish the exits. *)
Local Notation overflow := (two_classes StoredLength (Override 101)).
Local Notation run := (measurement_run (active true) (-1)%Z (-1)%Z 3 (start overflow 7)).
Example overflow_after_pop : follows_result true overflow 7 (Raised 5).
Proof. by apply prove_measure; first right. Qed.

Example failure_before_delete : run 3 (Raised 5) (start overflow 7).
Proof.
  apply (measured_pop_exact 100%Z 5 true 3 _ receiver_header (rows_before 7));
    first apply outer_start. by right.
Qed.

Example failure_after_delete :
  run 6 (Raised 5) (edit_state (start overflow 7) 3 receiver_header rows_after).
Proof.
  apply (measured_pop_exact 100%Z 5 true 3 _ receiver_header (rows_before 7));
    first apply outer_start. by left.
Qed.
