From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReservePool ListRuntime ListLength ListAllocation SizeDispatch.
From SnakeEyes.Palladium Require Import Sequences Examples PopExamples ListPop PopBootstrap
  PopPosition PopPositionCases PopPositionSafety PopCallerExamples.
From SnakeEyes.Examples.ListPop Require Import FastRead FastPosition FastAlias Observation.

Local Open Scope nat_scope.

(* Both signed arguments target the middle cell. The prefix and suffix
   contain different identities, so forgetting to shift the suffix would
   change the observable row. *)
Definition shift_methods := two_classes StoredLength StoredLength.
Definition shift_heap y :=
  <[7 := Some (sequence_record nested_header (Published ListPayload [4]))]>
    (pop_heap [4;y;6]).
Definition shift_world y :=
  storage (nested_start (shift_heap y) shift_methods 3 y receiver_header nested_header [4;y;6] [4]).
Definition shift_class y := if decide (3 = y) then 2 else 1.
Definition shift_answer y := if decide (3 = y) then 2%Z else 1%Z.

Section Shift.
  Context `{ !refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : nat -> loc.
  Variable outside : nat -> nat.
  Variable resident : nat -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects nat loc.
  Variable y : nat.
  Variable n : Z.
  Local Notation w := (shift_world y).
  Local Notation checked :=
    (position_execution 3 y receiver_header nested_header [4] [6] [4]
      (max_int ssize_t) 5 shift_methods w n).
  Local Notation changed := (changed_world 3 receiver_header [4] [6] w).

  Local Notation chosen := (selected_row 3 y receiver_header nested_header [4] [6] [4]).

  Theorem wp_shift_length client measure env helpers table fn p iv :
    y = 3 ∨ y = 7 -> n = 1%Z ∨ n = (-2)%Z ->
    fixed_blocks token 32 -> (0 < outside y)%nat -> (∀ s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some n ->
    generated_calls client measure -∗ list_length_entries env helpers measure fn -∗
    methods SeqMethods (ptr (shift_class y)) table -∗ method SeqMethods table (Some fn) -∗
    receiver p 3 -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p 3 ∗ ⌜val_to_Z v ssize_t = Some (shift_answer y)⌝ ∗
      ⌜checked⌝ ∗ observed_row token γ η ptr outside resident reserve changed
        3 receiver_header [4;6] None }}.
  Proof.
    iIntros (Hy Hn Hfixed Hpositive Hsame Hi) "Hcalls Hentries Hmethods Hmethod Hp Hw".
    have Hclass : shift_class y = sequence_class chosen.1 by destruct Hy as [-> | ->].
    have Hanswer : shift_answer y = Z.of_nat (length chosen.2) by destruct Hy as [-> | ->].
    iEval (rewrite Hclass) in "Hmethods".
    iPoseProof (wp_position_length token γ η ptr outside resident reserve effects 3 y [4] [6]
      receiver_header w 4%Z n nested_header [4] 5 shift_methods Hfixed ltac:(done)
      ltac:(apply outer_start) ltac:(apply nested_other) ltac:(by destruct Hn as [-> | ->])
      Hpositive Hsame ltac:(apply check_live_exact; by destruct Hy as [-> | ->])
      ltac:(by destruct Hy as [-> | ->])
      client measure env helpers table fn p iv Hi with "Hcalls Hentries Hmethods Hmethod Hp Hw")
      as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & %Hv & _ & $ & Hrows)".
    iSplit; first by rewrite Hanswer. by iDestruct "Hrows" as "[$ _]".
  Qed.
End Shift.
