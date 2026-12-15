From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Runtime Require Import Slices Length Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Indexed Reference Slices.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code Calls Deletion Operation ReadBounds Linked
  UseResult MeasuredMethod.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Context {Slot : Type}.
  Variable effects : sequence_effects Id loc.
  Variable model : slice_model (sequence_world Id) Id loc.
  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation owned := (tested_reference γ ptr).
  Local Notation first x items n :=
    (pop_effect model release x (pop_index (length items) n)).

  (* Link both clients. The same CPython decrement code handles a
     failed splice or the final release after a completed length call. *)
  Theorem wp_linked_measurement client pop get splice size measure dec p iv n x items w :
    arrays model = storage_arrays effects ->
    (∀ y s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some n -> storage_contents ListPayload w x = Some items ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size (pop_index (length items) n) -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    delete_one model runtime receiver splice -∗
    measure_on runtime owned lookup missing invoke (first x items n) w measure -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release lookup missing invoke (first x items n) w v }}.
  Proof.
    iIntros (Hmodel Hsame Hi Hitems) "Hclient Hpop Hread #Hcleanup Hslice Hmeasure Hp Hw".
    iApply (wp_use_result runtime owned release lookup missing invoke _ w
      client pop measure dec p iv n _ Hi with "Hclient Hmeasure [] []").
    - by iApply (linked_cleanup token γ η ptr outside resident reserve effects dec Hsame).
    - by iApply test_counted.
    - by iApply (wp_linked_pop token γ η ptr outside resident reserve effects model
        pop get splice size dec p iv n x items w Hmodel Hsame Hi Hitems
        with "Hpop Hread Hcleanup Hslice Hp Hw").
  Qed.

  Corollary linked_execution identify exception client p iv n x items w :
    arrays model = storage_arrays effects ->
    storage_contents ListPayload w x = Some items ->
    WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release lookup missing invoke (first x items n) w v }} -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_run_post runtime model release lookup missing invoke identify exception x n w v }}.
  Proof.
    iIntros (Hmodel Hitems) "H". iApply (wp_wand with "H"). iIntros (v) "[$ Hpost]".
    by iApply (measured_post_exact runtime model release lookup missing invoke
      identify exception x n w items ltac:(by rewrite Hmodel) with "Hpost").
  Qed.
End Linked.
