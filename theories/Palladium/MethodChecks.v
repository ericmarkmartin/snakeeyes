From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Indexed CheckGraph.
From SnakeEyes.Palladium Require Import Language Safety Sequences Examples Named NamedExamples
  Analysis Infer InferAdequacy MethodEffect MethodAppend MethodExamples MethodInfer MethodSound.

Local Open Scope string_scope.
Local Notation table f z := (replace_override 7 f z).
Local Notation initial := (starting_facts receiver_items).
Local Notation infer family handlers := (inspect_methods TrackUpdates 100%Z family handlers "x" initial).
Local Notation accept family handlers := (check_methods TrackUpdates 100%Z family handlers "x" initial).

Definition checked_method_client family handlers body (φ : outcome nat -> Prop) :=
  adequate (Λ := named_machine (effectful_methods example_model 5 handlers)) NotStuck
    (NamedFrame [("x",3)] [] body) (initial_state family,None)
    (λ out σ, φ out ∧ exit_valid objects out σ).

Lemma from_method_report family handlers body r φ :
  infer family handlers body = Some r -> (∀ out, admits 5 r out -> φ out) ->
  checked_method_client family handlers body φ.
Proof.
  apply (method_report_sound TrackUpdates 100%Z 5 (starting_heap family) 3
    receiver_header family receiver_items "x" handlers).
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
Qed.

Lemma from_method_check family handlers body z :
  accept family handlers body z = true ->
  checked_method_client family handlers body (λ out, out = Returned z).
Proof.
  apply (check_methods_sound TrackUpdates 100%Z 5 (starting_heap family) 3
    receiver_header family receiver_items "x" handlers).
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
Qed.

Example infer_saved_method :
  checked_method_client TuplePayload (table (Install StoredLength) 7%Z)
    (reads_through_alias "saved") (λ out, out = Returned 7%Z).
Proof. apply from_method_check. reflexivity. Qed.

Example infer_replaced_method :
  checked_method_client TuplePayload (table (Install StoredLength) 7%Z)
    (reads_through_alias "fresh") (λ out, out = Returned 2%Z).
Proof. apply from_method_check. reflexivity. Qed.

(* Read the payload through a second alias after a user-supplied
   method has had an opportunity to change it. *)
Definition read_after_method :=
  NCopy "alias" "x" (NCall (Install (Override 7)) "x"
    (NBindLength "ignored" "alias" (NCall (Install StoredLength) "alias"
      (NReturnLength "x")))).

Example changed_vs_preserved :
  checked_method_client ListPayload (table AppendSelf 7%Z)
    read_after_method (λ out, out = Returned 3%Z) ∧
  checked_method_client ListPayload (table Keep 7%Z)
    read_after_method (λ out, out = Returned 2%Z).
Proof. split; apply from_method_check; reflexivity. Qed.

Example infer_failing_method :
  checked_method_client ListPayload (table TryAppendSelf 7%Z) read_after_method
    (λ out, out = Returned 3%Z ∨ out = Raised 5).
Proof.
  eapply from_method_report with (r := Report (Some (singleton_range 3%Z)) true); first done.
  intros [z|e] Hout.
  - left. destruct Hout as [Hlo Hhi]. by rewrite (Z.le_antisymm _ _ Hhi Hlo).
  - right. by destruct Hout as [_ ->].
Qed.

Example infer_conversion_failure :
  checked_method_client ListPayload (table TryAppendSelf (-1)%Z) read_after_method
    (λ out, out = Raised 5).
Proof.
  eapply from_method_report with (r := only_error); first done.
  intros [z|e] Hout; first done. by destruct Hout as [_ ->].
Qed.

Example reject_stale_method_facts :
  accept ListPayload (table AppendSelf 7%Z) read_after_method 2%Z = false ∧
  accept ListPayload (table TryAppendSelf 7%Z) read_after_method 3%Z = false ∧
  accept TuplePayload (table (Install StoredLength) 7%Z) (reads_through_alias "fresh") 7%Z = false ∧
  infer TuplePayload (table AppendSelf 7%Z) read_after_method = None ∧
  infer ListPayload (table AppendSelf 7%Z) (named_alias Reconfigure) = None.
Proof. by repeat split. Qed.

(* The primitive checker is sound for its own method table. Reusing
   its answer for a different implementation would be unsound. *)
Example changing_the_table_needs_a_new_check :
  check_value TrackUpdates 100%Z ListPayload "x" initial
    (named_alias (Install (Override 7))) 7%Z = true ∧
  ¬ checked_method_client ListPayload (table TryAppendSelf 7%Z)
    (named_alias (Install (Override 7))) (λ out, out = Returned 7%Z).
Proof.
  split; first done. intros Hsafe.
  have Hfailure := proj2 (append_failed_before_return 100%Z 7%Z).
  have Hexec := proj2 (erased_steps_nsteps _ _) (ex_intro _ 3 (ex_intro _ [] Hfailure)).
  by destruct (adequate_result _ _ _ _ Hsafe [] _ (Raised 5) Hexec) as [Hbad _].
Qed.
