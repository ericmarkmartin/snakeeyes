From Stdlib Require Import String ZArith Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Indexed CheckGraph.
From SnakeEyes.Palladium Require Import Language Safety Sequences Examples Named NamedExamples
  Analysis Infer InferAdequacy MethodEffect MethodInfer MethodSound MethodChecks
  DynamicMethods DynamicSound.

Local Open Scope string_scope.
Local Notation initial := (starting_facts receiver_items).
Local Notation infer family rows := (inspect_table TrackUpdates 100%Z family rows "x" initial).

Lemma from_dynamic_check family rows body r φ :
  infer family rows body = Some r ->
  (∀ out, admits 5 r out -> φ out) ->
  checked_method_client family (table_lookup rows) body φ.
Proof.
  apply (table_sound TrackUpdates 100%Z 5 (starting_heap family) 3
    receiver_header family receiver_items "x").
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
Qed.

(* Reconfiguration can choose any slot, including one with no
   registered implementation or a missing slot. After the call the
   receiver is switched back to its stored length. *)
Definition dynamic_rows : method_table :=
  [(Override 7, (ClearList, 0%Z)); (Override 8, (AppendSelf, 1%Z))].

Definition through_dynamic (next : named string hook) :=
  NCopy "alias" "x" (NCall Reconfigure "x"
    (NBindLength "n" "alias" (NCall (Install StoredLength) "alias" next))).

Definition read_dynamic := through_dynamic (NReturnLength "x").
Definition guarded_dynamic :=
  through_dynamic (NIfZero "n" (NReturnConstant 2%Z) (NReturnLength "x")).

Example unguarded_dynamic_interval :
  infer ListPayload dynamic_rows read_dynamic =
    Some (Report (Some (Interval 0%Z 3%Z)) true).
Proof. done. Qed.

(* Clearing the list always returned zero. The nonzero branch may
   observe two elements or three, but cannot observe the empty list.
   This fact would be lost by merging the paths before checking next. *)
Theorem dynamic_branch_safe :
  checked_method_client ListPayload (table_lookup dynamic_rows) guarded_dynamic
    (λ out, out = Returned 2%Z ∨ out = Returned 3%Z ∨ out = Raised 5).
Proof.
  eapply from_dynamic_check with (r := Report (Some (Interval 2%Z 3%Z)) true); first done.
  intros [z|e] Hout.
  - change (2 <= z <= 3)%Z in Hout. destruct (Z.eq_dec z 2) as [->|Hn]; first by left.
    right. left. f_equal. lia.
  - by destruct Hout as [_ ->]; right; right.
Qed.

Example dynamic_preserving_tuple :
  checked_method_client TuplePayload (table_lookup [(Override 7, (Keep, 0%Z))])
    read_dynamic (λ out, out = Returned 2%Z ∨ out = Raised 5).
Proof.
  eapply from_dynamic_check with (r := Report (Some (singleton_range 2%Z)) true); first done.
  intros [z|e] Hout.
  - left. destruct Hout as [Hlo Hhi]. by rewrite (Z.le_antisymm _ _ Hhi Hlo).
  - right. by destruct Hout as [_ ->].
Qed.

(* An incompatible method might be called after arbitrary
   reconfiguration. It is irrelevant when another slot is known,
   or when a preceding table entry shadows that method. *)
Example dynamic_rejected_and_shadowed :
  infer TuplePayload dynamic_rows guarded_dynamic = None ∧
  infer TuplePayload dynamic_rows (NReturnLength "x") = Some (single_value 2%Z) ∧
  infer TuplePayload [(Override 7,(Keep,0%Z)); (Override 7,(AppendSelf,1%Z))] read_dynamic =
    Some (Report (Some (singleton_range 2%Z)) true).
Proof. by repeat split. Qed.

(* A failing conversion after a mutation aborts before the read. *)
Example dynamic_conversion_ends_path :
  infer ListPayload [(Override 7,(ClearList,0%Z)); (Override 8,(AppendSelf,(-1)%Z))]
    guarded_dynamic = Some (Report (Some (singleton_range 2%Z)) true).
Proof. done. Qed.
