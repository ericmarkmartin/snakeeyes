From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Initialization Examples Safety
  Decision ReturnObject ReturnSafety DecisionObject TruthPriority Select
  DrainProfile DrainProgram DrainingLength DrainSafety.

(* The length method removes a self-edge while one or two locals
   still hold the same object. No unaliased-receiver premise. *)
Lemma one_self_ready : drain_input 3 receiver_header one_self [3].
Proof.
  split; last done. apply put_consistent, put_consistent.
  by apply (initial_consistent (starting_heap ListPayload) 3 receiver_header
      ListPayload receiver_items).
Qed.

Lemma one_self_closed : heap_closed (objects one_self).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma one_self_reserved : live (objects one_self) 5.
Proof. by apply check_live_exact. Qed.

Example guarded_self_clears :
  adequate (Λ := decision_machine draining_model draining_test) NotStuck
    (enter [3] [] guarded_length) (one_self,None)
    (λ out σ, out = Returned 0%Z ∧ σ = (now_empty,None) ∧ exit_valid objects out σ).
Proof.
  exact (guarded_drain_safe draining_model 5 3 receiver_header one_self [3] ltac:(done)
    (saved_count_profile _ _ _ _) one_self_closed one_self_reserved one_self_ready).
Qed.

Example both_operands_self how :
  adequate (Λ := decision_machine (return_model draining_model) (result_query draining_test))
    NotStuck (enter [3;3] [] (short_circuit how tt)) ((one_self,None),None)
    (object_exit objects (λ after r, after = now_empty ∧ r = Returned 3)).
Proof.
  have Hx : live (objects one_self) 3 by apply check_live_exact.
  destruct how; exact (draining_choice_safe draining_model 5 3 receiver_header one_self [3]
    (saved_count_profile _ _ _ _) one_self_closed one_self_reserved one_self_ready _ 3 Hx).
Qed.

(* A small abstract bound makes failure reachable. The very first
   primitive count raises, before the method can remove the edge. *)
Local Notation limited := (saved_count_model 0%Z 5 3).
Example guarded_overflow_preserves_self :
  adequate (Λ := decision_machine limited (count_question limited)) NotStuck
    (enter [3] [] guarded_length) (one_self,None)
    (λ out σ, out = Raised 5 ∧ σ = (one_self,Some 5) ∧ exit_valid objects out σ).
Proof.
  exact (guarded_drain_safe limited 5 3 receiver_header one_self [3] ltac:(done)
    (saved_count_profile _ _ _ _) one_self_closed one_self_reserved one_self_ready).
Qed.
