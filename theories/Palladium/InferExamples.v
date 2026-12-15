From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Indexed CheckGraph.
From SnakeEyes.Palladium Require Import Language Safety Sequences Examples Named NamedExamples
  Analysis Infer InferAdequacy.

Local Open Scope string_scope.
Local Notation initial := (starting_facts receiver_items).
Local Notation inspect mode family := (analyze_named mode 100%Z family "x" initial).
Local Notation exact_value mode family := (check_value mode 100%Z family "x" initial).

Lemma checked_example mode family body r :
  inspect mode family body = Some r ->
  named_safe family body (λ out σ, admits 5 r out ∧ exit_valid objects out σ).
Proof.
  apply (analyze_named_sound mode 100%Z 5 (starting_heap family) 3 receiver_header family
    receiver_items "x").
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
Qed.

Lemma checked_value mode family body z :
  exact_value mode family body z = true ->
  named_safe family body (λ out σ, out = Returned z ∧ exit_valid objects out σ).
Proof.
  apply (check_value_sound mode 100%Z 5 (starting_heap family) 3 receiver_header family
    receiver_items "x").
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
Qed.

(* These proofs compute the checker result. No hand-written
   intermediate types or calls to individual typing rules appear. *)
Example preserving_alias :
  named_safe TuplePayload (named_alias Keep)
    (λ out σ, out = Returned 2%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value ForgetWrites). reflexivity. Qed.

Example appended_alias :
  named_safe ListPayload (named_alias AppendSelf)
    (λ out σ, out = Returned 3%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.

Example reconfigured_alias :
  named_safe TuplePayload (named_alias (Install (Override 7)))
    (λ out σ, out = Returned 7%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.

Example rejects_stale_guarantees :
  exact_value TrackUpdates ListPayload (named_alias AppendSelf) 2%Z = false ∧
  exact_value TrackUpdates TuplePayload (named_alias (Install (Override 7))) 2%Z = false ∧
  exact_value TrackUpdates TuplePayload (named_alias Reconfigure) 2%Z = false.
Proof. by repeat split. Qed.

(* Forgetting a write also rejects a true claim that would require
   the stronger callback summary. *)
Example respects_write_footprints :
  inspect ForgetWrites ListPayload (named_alias AppendSelf) =
    Some (Report (Some (Interval 0 100)) true) ∧
  inspect ForgetWrites TuplePayload (named_alias (Install (Override 7))) =
    Some (Report (Some (Interval 0 100)) true) ∧
  exact_value ForgetWrites ListPayload (named_alias AppendSelf) 3%Z = false ∧
  exact_value ForgetWrites TuplePayload (named_alias (Install (Override 7))) 7%Z = false.
Proof. by repeat split. Qed.

Example rejected_payload_kind :
  inspect TrackUpdates TuplePayload (named_alias AppendSelf) = None.
Proof. reflexivity. Qed.

Definition twice :=
  NCopy "y" "x" (NCopy "z" "y" (NCall AppendSelf "z"
    (NCall AppendSelf "x" (NReturnLength "y")))).

Example three_aliases :
  named_safe ListPayload twice
    (λ out σ, out = Returned 4%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.

Definition saved :=
  NCopy "y" "x" (NBindLength "old" "y" (NCall AppendSelf "y" (NReturnScalar "old"))).

Example reads_saved_value :
  named_safe ListPayload saved
    (λ out σ, out = Returned 2%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value ForgetWrites). reflexivity. Qed.

Definition restored :=
  NCall Reconfigure "x" (NCall (Install StoredLength) "x" (NReturnLength "x")).

Example retains_independent_payload :
  named_safe TuplePayload restored
    (λ out σ, out = Returned 2%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.

Definition classify_after (f : hook) :=
  NCopy "y" "x" (NCall f "y" (NBindLength "n" "x"
    (NIfZero "n" (NReturnConstant 40) (NReturnConstant 80)))).

Example branch_on_clear :
  named_safe ListPayload (classify_after ClearList)
    (λ out σ, out = Returned 40%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.

Example branch_with_unknown_slot :
  named_safe TuplePayload (classify_after Reconfigure)
    (λ out σ, admits 5 (Report (Some (Interval 40 80)) true) out ∧ exit_valid objects out σ).
Proof. apply (checked_example TrackUpdates). reflexivity. Qed.

Example possible_resize_failure :
  named_safe ListPayload (named_alias TryAppendSelf)
    (λ out σ, admits 5 (Report (Some (singleton_range 3)) true) out ∧ exit_valid objects out σ).
Proof. apply (checked_example TrackUpdates). reflexivity. Qed.

Example success_does_not_exclude_failure :
  exact_value TrackUpdates ListPayload (named_alias TryAppendSelf) 3%Z = false.
Proof. reflexivity. Qed.

Example unrepresentable_length :
  named_safe TuplePayload (classify_after (Install (Override 101)))
    (λ out σ, admits 5 only_error out ∧ exit_valid objects out σ).
Proof. apply (checked_example TrackUpdates). reflexivity. Qed.


(* The continuation reads an item, a command outside this analysis.
   Its indices are valid and a first-instruction exception makes the
   read unreachable. *)
Example skipped_read_after_abort :
  named_safe TuplePayload
    (NCall AbortCall "x" (NBindItem "item" "x" 0 (NReturnLength "item")))
    (λ out σ, admits 5 only_error out ∧ exit_valid objects out σ).
Proof. apply (checked_example TrackUpdates). reflexivity. Qed.

Example unreachable_still_requires_scope :
  inspect TrackUpdates TuplePayload (NCall AbortCall "x" (NReturnLength "missing")) = None.
Proof. reflexivity. Qed.
