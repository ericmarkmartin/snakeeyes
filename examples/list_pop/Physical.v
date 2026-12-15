From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion ListClearFrame ListResizeFrame ListSliceFrame ListSliceApi
  ListSliceMemory ReleaseCode.
From SnakeEyes.Examples.ListPop Require Import Linked Deletion.
From SnakeEyes.Runtime Require Import Effects Length.
From SnakeEyes.CAPI Require Import Indexed Reference.
From SnakeEyes.Palladium Require Import Language ListPop.
From SnakeEyes.Examples.ListPop Require Import Code CPythonSlice Operation ReadBounds
  UseResult LinkedMethod LinkedLength MeasuredMethod.

Section Installed.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Variable model : slice_model (sequence_world Id) Id loc.

  (* The caller and the nested pop use the same public decrement.
     A negative position that remains negative after adjustment needs
     the unsigned guard adapter exposed by pop_reads. *)
  Definition physical_program client dec count n : iProp Σ :=
    (∃ get splice size,
      fntbl_entry client (impl_client_list_pop get splice size dec) ∗
      pop_reads token γ η ptr outside resident reserve effects get size (pop_index count n) ∗
      pop_deletion token γ η ptr outside resident o g d t interp cls mt effects splice dec)%I.

  Context {Slot F : Type}.
  Variable identify : sequence_world Id -> loc -> Id.
  Hypothesis profile : deletion_profile token interp effects model.
  Local Notation owned := (tested_reference γ ptr).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation first x items n := (pop_effect model release x (pop_index (length items) n)).

  Theorem wp_physical_pop (base : runtime_model (sequence_world Id) Id Slot F)
      client dec p iv n x items w :
    val_to_Z iv ssize_t = Some n -> storage_contents ListPayload w x = Some items ->
    physical_program client dec (length items) n -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ linked_exit token γ η ptr outside resident reserve
      effects model base identify p x w items n }}.
  Proof.
    iIntros (Hi Hitems) "Hprogram Hp Hw".
    iDestruct "Hprogram" as (get splice size) "(Hclient & Hread & Hdeletion)".
    iDestruct (installed_deletion token γ η ptr outside resident o g d t interp cls mt effects model
      splice dec profile with "Hdeletion")
      as "[Hcleanup Hslice]".
    destruct profile as [_ Hmodel Hsame _ _].
    by iApply (wp_linked_pop_method token γ η ptr outside resident reserve effects model
      base identify client get splice size dec p iv n x items w Hmodel Hsame Hi Hitems
      with "Hclient Hread Hcleanup Hslice Hp Hw").
  Qed.

  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Variable exception : sequence_world Id -> Id -> Prop.

  (* The trace ends at the call to the selected length method. Physical
     cleanup of a returned temporary can take a further runtime step,
     and this step can itself run a finalizer. *)
  Theorem wp_physical_length client pop measure dec p iv n x items w :
    val_to_Z iv ssize_t = Some n -> storage_contents ListPayload w x = Some items ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    physical_program pop dec (length items) n -∗
    measure_on runtime owned lookup missing invoke (first x items n) w measure -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_run_post runtime model release lookup missing invoke identify exception x n w v }}.
  Proof.
    iIntros (Hi Hitems) "Hclient Hprogram Hmeasure Hp Hw".
    iDestruct "Hprogram" as (get splice size) "(Hpop & Hread & Hdeletion)".
    iDestruct (installed_deletion token γ η ptr outside resident o g d t interp cls mt effects model
      splice dec profile with "Hdeletion")
      as "[Hcleanup Hslice]".
    destruct profile as [_ Hmodel Hsame _ _].
    iApply (linked_execution token γ η ptr outside resident reserve effects model
      lookup missing invoke identify exception client p iv n x items w Hmodel Hitems).
    by iApply (wp_linked_measurement token γ η ptr outside resident reserve effects model
      lookup missing invoke client pop get splice size measure dec p iv n x items w
      Hmodel Hsame Hi Hitems with "Hclient Hpop Hread Hcleanup Hslice Hmeasure Hp Hw").
  Qed.
End Installed.
