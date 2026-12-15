From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Initialization Examples Named Lowering
  Correspondence ReturnObject ReturnSafety ReturnSequences.

Local Open Scope string_scope.
Definition return_exampleΣ : gFunctors :=
  #[exampleΣ; ghost_varΣ (machine_state (result_world (sequence_state nat) nat) nat)].
Definition named_take n : named string (result_call hook) :=
  NBindItem "item" "list" n (NCall (Invoke ClearList) "list" (NReturnObject "item")).

Lemma named_take_compiles n : lower ["list"] [] (named_take n) = Some (take_item n).
Proof. done. Qed.

Local Notation model := (return_model example_model).
Local Notation start h items := (sequence_start h 3 receiver_header ListPayload items).

Definition named_take_safe h items n expected :=
  adequate (Λ := named_machine (Name := string) model) NotStuck
    (NamedFrame [("list",3)] [] (named_take n)) ((start h items,None),None)
    (object_exit objects (take_exit 3 receiver_header items expected)).

Lemma derive_named_take h items n expected :
  heap_closed h -> object_at h 3 (sequence_record receiver_header (Published ListPayload items)) ->
  live h 5 -> item_result 5 items n = expected ->
  named_take_safe h items n expected.
Proof.
  intros Hclosed Hx Hfault <-.
  eapply lift_lowered; first apply named_take_compiles.
  by apply (take_safety 100%Z 5 3 receiver_header items n return_exampleΣ).
Qed.

(* All initial edges to 4 have gone away by the time the object
   leaves the frame. The caller has its own root. *)
Example returns_detached_item :
  named_take_safe (starting_heap ListPayload) receiver_items 0 (Returned 4).
Proof.
  apply derive_named_take; [apply check_closed_exact| |apply check_live_exact|]; done.
Qed.

Example out_of_bounds_keeps_list :
  named_take_safe (starting_heap ListPayload) receiver_items 2 (Raised 5).
Proof.
  apply derive_named_take; [apply check_closed_exact| |apply check_live_exact|]; done.
Qed.

(* Local 0 and local 1 now denote the very same object. The clear
   operation removes a self-edge and publication retains the receiver
   itself, with the empty payload. *)
Definition self_heap : object_heap nat :=
  <[3 := Some (sequence_record receiver_header (Published ListPayload [3]))]>
    (starting_heap ListPayload).

Example returns_cleared_receiver :
  named_take_safe self_heap [3] 0 (Returned 3).
Proof.
  apply derive_named_take; [apply check_closed_exact| |apply check_live_exact|]; done.
Qed.

Example self_execution :
  language.nsteps (Λ := palladium model) 4
    ([Running [3] (take_item 0)], ((start self_heap [3],None),None)) []
    ([Finished (Returned 0%Z)], ((clear_payload (start self_heap [3]) 3 receiver_header,Some 3),None)).
Proof.
  apply (take_steps_hit 100%Z 5 3 (start self_heap [3]) receiver_header [3] 0);
    [by rewrite /= lookup_singleton_eq|done].
Qed.

Example miss_execution :
  language.nsteps (Λ := palladium model) 1
    ([Running [3] (take_item 2)], ((initial_state ListPayload,None),None)) []
    ([Finished (Raised 5)], ((initial_state ListPayload,None),Some 5)).
Proof.
  apply (take_steps_miss 100%Z 5 3 (initial_state ListPayload) receiver_header receiver_items 2);
    [by rewrite /= lookup_singleton_eq|done].
Qed.
