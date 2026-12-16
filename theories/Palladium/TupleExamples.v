From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Identity Examples Initialization
  FrameLink FrameExecution FrameSafety TupleReaders TupleSafety TupleTrace.

(* Positions 0 and 1 alias. Position 2 is different and position 3
   contains the reserved exception itself. The tuple subclass has a
   raising length method. Reading its storage does not invoke it. *)
Definition tuple_items := [4;4;6;5].
Definition tuple_heap : object_heap nat :=
  <[3 := Some (sequence_record receiver_header (Published TuplePayload tuple_items))]>
    (starting_heap TuplePayload).
Definition tuple_world :=
  storage (sequence_start tuple_heap 3 receiver_header TuplePayload tuple_items).
Definition tuple_state := SequenceState tuple_world {[2 := RaisingLength]}.

Lemma tuple_valid : heap_closed tuple_heap ∧ consistent tuple_world ∧ live tuple_heap 5.
Proof.
  split; first by apply check_closed_exact.
  split; [by apply initial_consistent|by apply check_live_exact].
Qed.

Definition tuple_case wanted i j count value :=
  let m := paired_model 100%Z 5 (3,wanted) in
  let program := tuple_pair 3 i j in
  let start := inl ((tuple_state,None),None) in
  adequate (Λ := linked_machine m) NotStuck program start
    (caller_exit objects (λ out σ, out = value ∧
      payloads (storage σ.1) !! 3 = Some (receiver_header,Published TuplePayload tuple_items) ∧
      live (objects σ.1) 3)) ∧
  (∀ k out final, linked_run m program start k out final <->
    k = count ∧ out = value ∧ final = (tuple_state,pending_error value)).

Theorem tuple_check wanted i j :
  tuple_case wanted i j (readers_cost wanted tuple_items i j)
    (readers_answer 5 wanted tuple_items i j).
Proof.
  destruct tuple_valid as (Hclosed & Hvalid & Hlive). split.
  - by apply tuple_readers_safe.
  - by apply (tuple_trace _ _ _ _ receiver_header).
Qed.

Example repeated_identity : tuple_case 4 0%Z 1%Z 8 (Returned 1%Z).
Proof. apply tuple_check. Qed.

Example caught_mismatch : tuple_case 4 1%Z 2%Z 9 (Returned 0%Z).
Proof. apply tuple_check. Qed.

Example escaping_mismatch : tuple_case 4 2%Z 1%Z 5 (Raised 5).
Proof. apply tuple_check. Qed.

Example failing_first : tuple_case 4 (-1)%Z 0%Z 2 (Raised 5).
Proof. apply tuple_check. Qed.

Example failing_second : tuple_case 4 0%Z 4%Z 6 (Raised 5).
Proof. apply tuple_check. Qed.

Example caught_reserved : tuple_case 5 3%Z 1%Z 9 (Returned 0%Z).
Proof. apply tuple_check. Qed.

Example escaping_reserved : tuple_case 4 3%Z 1%Z 5 (Raised 5).
Proof. apply tuple_check. Qed.
