From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples Named Analysis
  Identity PairAnalysis PairBootstrap.

Local Open Scope string_scope.

(* The runtime has two distinct lists. They may share a class.
   Either list, or a third object, can be the dynamic first item. *)
Definition receivers := (3,7).
Definition pair_kinds := (ListPayload,ListPayload).
Definition pair_headers (shared : bool) :=
  (receiver_header,SequenceHeader (if shared then 2 else 1) ∅ []).
Definition pair_rows head := ([head;4],[4]).
Definition two_lists shared head : object_heap nat :=
  let headers := pair_headers shared in
  <[3 := Some (sequence_record headers.1 (Published ListPayload [head;4]))]>
  (<[7 := Some (sequence_record headers.2 (Published ListPayload [4]))]>
    (starting_heap ListPayload)).

Local Notation model := (paired_model 100%Z 5 receivers).
Local Notation profile shared := (profile_of (pair_headers shared) pair_kinds).
Local Notation state shared head :=
  (pair_start (two_lists shared head) receivers (pair_headers shared) pair_kinds (pair_rows head)).
Definition test_pair mode shared :=
  analyze_named_pair mode 100%Z (profile shared) "a" "b" (starting_pair (pair_rows 7)).

Definition pair_safe shared head body z :=
  adequate (Λ := named_machine (Name := string) model) NotStuck
    (NamedFrame [("a",3);("b",7)] [] body) (state shared head,None)
    (λ out σ, out = Returned z ∧ exit_valid objects out σ).

Lemma from_pair_check mode shared head body z :
  head = 3 ∨ head = 4 ∨ head = 7 ->
  check_pair mode 100%Z (profile shared) "a" "b" (starting_pair (pair_rows head)) body z = true ->
  pair_safe shared head body z.
Proof.
  intros Hhead Hchecked.
  apply (check_pair_sound mode 100%Z 5 (two_lists shared head) receivers (pair_headers shared)
    pair_kinds (pair_rows head) "a" "b"); [done| |done|done| |done].
  - apply check_closed_exact. destruct Hhead as [-> | [-> | ->]]; destruct shared; done.
  - apply check_live_exact. by destruct shared.
Qed.

(* Loading creates one symbolic origin and copying preserves it.
   Checking candidate therefore justifies mutating alias. *)
Definition guarded_update action name : named string paired_call :=
  NBindItem "candidate" "a" 0 (NCopy "alias" "candidate"
    (NTryCall (RequireIdentity Second) "candidate"
      (NCall (ApplyHook action) "alias" (NReturnLength name))
      "mismatch" (NReturnLength "a"))).

Example guarded_mutation :
  test_pair TrackUpdates true (guarded_update AppendSelf "b") = Some (single_value 2%Z) ∧
  test_pair ForgetWrites true (guarded_update AppendSelf "a") = Some (single_value 2%Z).
Proof. done. Qed.

Example update_alias_when_matched :
  pair_safe true 7 (guarded_update AppendSelf "b") 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example mismatch_preserves_first :
  pair_safe true 4 (guarded_update AppendSelf "b") 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example distinct_payload_preserved :
  pair_safe true 7 (guarded_update AppendSelf "a") 2%Z.
Proof. apply (from_pair_check ForgetWrites); [by right; right|done]. Qed.

Example reject_unguarded_mutation :
  test_pair TrackUpdates true (NBindItem "candidate" "a" 0
    (NCall (ApplyHook AppendSelf) "candidate" (NReturnLength "b"))) = None.
Proof. done. Qed.

(* A guard mismatch has placed the caught exception at local 0.
   The alias remains known to differ from b in the inner test, so
   its apparently possible 99 branch can be discarded. *)
Definition repeat_guard : named string paired_call :=
  NBindItem "candidate" "a" 0 (NCopy "alias" "candidate"
    (NTryCall (RequireIdentity Second) "candidate" (NReturnLength "a") "first_error"
      (NTryCall (RequireIdentity Second) "alias" (NReturnConstant 99)
        "second_error" (NReturnLength "a")))).

Example mismatch_refines_every_copy :
  pair_safe false 3 repeat_guard 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by left|done]. Qed.

Definition install_on_b : named string paired_call :=
  NCall (ApplyHook (Install (Override 7))) "b" (NReturnLength "a").

Example class_slot_effects :
  test_pair TrackUpdates true install_on_b = Some (single_value 7%Z) ∧
  test_pair TrackUpdates false install_on_b = Some (single_value 2%Z) ∧
  test_pair ForgetWrites false install_on_b = Some (single_value 2%Z) ∧
  test_pair ForgetWrites true install_on_b = Some (Report (Some (Interval 0 100)) true).
Proof. done. Qed.

Example shared_class_changes_length :
  pair_safe true 7 install_on_b 7%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example distinct_class_keeps_length :
  pair_safe false 7 install_on_b 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example joined_slot_effects :
  test_pair TrackUpdates true (guarded_update (Install (Override 7)) "a") =
    Some (Report (Some (Interval 2 7)) false) ∧
  test_pair TrackUpdates false (guarded_update (Install (Override 7)) "a") =
    Some (single_value 2%Z) ∧
  test_pair TrackUpdates false (NCall (ApplyHook Reconfigure) "b" (NReturnLength "a")) =
    Some (Report (Some (Interval 0 100)) true).
Proof. done. Qed.


(* Both measurements use the first object, with a slot update through
   the second object in between. The branch consumes the saved scalar. *)
Definition saved_or_fresh name : named string paired_call :=
  NBindLength "saved" "a"
    (NCall (ApplyHook (Install (Override 7))) "b"
      (NBindLength "fresh" "a"
        (NIfZero "saved" (NReturnConstant 99) (NReturnScalar name)))).

Example saved_scalar_survives_other_update :
  pair_safe true 4 (saved_or_fresh "saved") 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example fresh_scalar_uses_shared_slot :
  pair_safe true 4 (saved_or_fresh "fresh") 7%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example separate_slot_preserves_both :
  pair_safe false 4 (saved_or_fresh "fresh") 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example saved_survives_forgetting :
  test_pair ForgetWrites true (saved_or_fresh "saved") =
    Some (Report (Some (singleton_range 2)) true) ∧
  test_pair ForgetWrites true (saved_or_fresh "fresh") =
    Some (Report (Some (Interval 0 100)) true).
Proof. done. Qed.
