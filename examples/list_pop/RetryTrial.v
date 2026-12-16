From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices Length.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Size.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion SizeDispatch ListLength ReserveFields CountWord.
From SnakeEyes.Palladium Require Import Language Sequences ListPop RelativeIndex PopPositionCases
  PopPositionSafety ErrorMapping RetryBehavior RetryTrace ForeignReplay.
From SnakeEyes.Examples.ListPop Require Import Code Hit Protected MeasuredMethod Fallible
  ReserveModel RetryCall SelfMeasurement BuiltIn Observation FastAlias Method ClearReserve.

From SnakeEyes.Palladium Require Import PopBootstrap PopCallerExamples RetryExamples.
From SnakeEyes.Examples.ListPop Require Import RetryAlias RetryRejected RejectedLength.

Section Trial.
  Local Open Scope nat_scope.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : nat -> loc.
  Variable outside : nat -> nat.
  Variable resident : nat -> Prop.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects nat loc.
  Variable base : slice_model (sequence_world nat) nat loc.
  Variable y : nat.
  Local Notation initial := (retry_world y).
  Local Notation high := (upper_half (last_resort interp)).
  Local Notation program := (hit_program token γ η ptr outside resident o g d t interp cls mt effects).
  Local Notation hd := nested_header.

  (* Identity 5 stands for any reported MemoryError. Each physical
     outcome also retains the actual pending exception pointer. *)
  Definition trial_result fn :=
    retry_result token γ η ptr outside resident o g d t interp cls mt effects base
      3 y [] [4] hd initial (-2)%Z (λ _ _, 5) (λ _ e, e = 5) hd [] 5 retry_methods fn.

  Theorem wp_retry_trial client retry clear pop measure dec env helpers table fn p iv :
    y = 3 ∨ y = 7 ->
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> val_to_Z iv ssize_t = Some (-2)%Z ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗
    program pop dec -∗ list_length_entries env helpers measure fn -∗
    methods SeqMethods (ptr 1) table -∗ method SeqMethods table (Some fn) -∗
    receiver p 3 -∗ runtime initial None -∗ high -∗
    WP call_index client p iv {{ trial_result fn p }}.
  Proof.
    intros Hy Hsigned Hsame Hpos Hi. destruct (trial_closed y Hy) as (_ & _ & Hlive).
    have Hclass : sequence_class (selected_row 3 y hd hd [] [4] []).1 = 1
      by destruct Hy as [-> | ->].
    rewrite -{1}Hclass. apply (wp_retry_stored token γ η ptr outside resident o g d t interp cls mt
      effects base 3 y [] [4] hd initial (-2)%Z (λ _ _, 5) (λ _ e, e = 5) hd [] 5 retry_methods
      fn client retry clear pop measure dec env helpers table p iv Hsigned Hsame Hpos); try done.
    - by apply outer_start.
    - by apply nested_other.
    - by rewrite Hclass.
  Qed.
  (* The subclass in check_retry uses an installed raising slot.
     Both a final refusal and a successful removal followed by slot
     failure leave a pending MemoryError. *)
  Definition rejecting_trial_result fn :=
    retry_rejection token γ η ptr outside resident o g d t interp cls mt effects base
      3 3 [] [4] hd (retry_world 3) (-2)%Z (λ _ _, 5) (λ _ e, e = 5) hd [] 5 rejecting_methods fn.

  Theorem wp_retry_error_trial client retry clear pop measure dec env table fn p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside 3)%nat -> val_to_Z iv ssize_t = Some (-2)%Z ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗
    program pop dec -∗ reject_entries o g d env measure fn -∗
    methods SeqMethods (ptr 1) table -∗ method SeqMethods table (Some fn) -∗
    receiver p 3 -∗ runtime (retry_world 3) None -∗ high -∗
    WP call_index client p iv {{ rejecting_trial_result fn p }}.
  Proof.
    intros Hsigned Hsame Hpos Hi. destruct (trial_closed 3 (or_introl eq_refl)) as (_ & _ & Hlive).
    by apply (wp_retry_rejected token γ η ptr outside resident o g d t interp cls mt
      effects base 3 3 [] [4] hd (retry_world 3) (-2)%Z (λ _ _, 5) (λ _ e, e = 5) hd [] 5
      rejecting_methods fn client retry clear pop measure dec env table p iv Hsigned Hsame Hpos).
  Qed.
End Trial.
