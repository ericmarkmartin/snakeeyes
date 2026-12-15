From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion ListClearFrame ListResizeFrame ListSliceFrame ListSliceApi
  ListSliceMemory ReleaseCode.
From SnakeEyes.Examples.ListPop Require Import Linked Deletion.
From SnakeEyes.Runtime Require Import Ssize Length Effects.
From SnakeEyes.CAPI Require Import Indexed Reference.
From SnakeEyes.CPython Require Import ListSizeApi.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code CPythonSlice Operation ReadBounds Calls
  UseResult LinkedLength MeasuredMethod Protected FastRead Normalize.

Section Hit.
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
  Local Notation owned := (tested_reference γ ptr).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).

  Definition hit_program client dec : iProp Σ :=
    (∃ get splice size, fntbl_entry client (impl_client_list_pop get splice size dec) ∗
      generated_reads get size ∗
      pop_deletion token γ η ptr outside resident o g d t interp cls mt effects splice dec)%I.

  Hypothesis profile : deletion_profile token interp effects model.
  Variable n : Z.
  Variable x y : Id.
  Variable items : list Id.
  Variable w : sequence_world Id.
  Local Notation i := (pop_index (length items) n).
  Local Notation first := (pop_effect model release x i).
  Hypothesis Hitems : storage_contents ListPayload w x = Some items.
  Hypothesis Hhit : at_index items i = Some y.

  (* The guard cannot fail. Only the splice can reject the update.
     The same installed release code handles the temporary on either
     rollback or eventual return to the measuring caller. *)
  Theorem wp_fallible_pop client dec p iv :
    val_to_Z iv ssize_t = Some n ->
    hit_program client dec -∗ receiver p x -∗ runtime w None -∗
    decref_spec runtime owned release dec ∗
    WP call_index client p iv {{ pop_post model release runtime receiver owned p x w i }}.
  Proof.
    iIntros (Hi) "Hprogram Hp Hw".
    iDestruct "Hprogram" as (get splice size) "(Hclient & Hread & Hdeletion)".
    iDestruct (installed_deletion token γ η ptr outside resident o g d t interp cls mt effects
      model splice dec profile with "Hdeletion") as "[Hcleanup Hslice]".
    destruct profile as [_ Hmodel Hsame _ _].
    iPoseProof (linked_cleanup token γ η ptr outside resident reserve effects dec Hsame
      with "Hcleanup") as "#Hdec".
    iSplit; first done.
    iDestruct (read_selected_hit token γ η ptr outside resident reserve effects x w
      get size items i y Hitems Hhit with "Hread") as "[Hsize Hget]".
    iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
      as %(len & Hview & Hlen).
    have Hbound : (Z.of_nat (length items) ≤ max_int ssize_t)%Z
      by rewrite -Hlen; apply (proj2 (ssize_range _)).
    iApply (wp_pop_steps get splice size dec p _ client iv n (length items) Hi with "Hclient").
    iApply (size_then_get runtime receiver list_size_view get splice size dec p x n w
      (length items) len _ Hview Hlen with "Hsize [Hget Hslice] Hp Hw").
    iIntros "Hp Hw" (idx Hi').
    iPoseProof ("Hget" $! p idx with "[//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hp & Href & Hw)".
    iApply (remove_fetched model release runtime receiver owned splice dec p x items i w
      y idx v ltac:(by rewrite Hmodel) Hbound Hhit Hi' with "Hslice Hdec [] Hp Href Hw").
    by iApply test_counted.
  Qed.

  Context {Slot : Type}.
  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.

  Theorem wp_fallible_length client pop measure dec p iv :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    hit_program pop dec -∗ measure_on runtime owned lookup missing invoke first w measure -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_run_post runtime model release lookup missing invoke identify exception x n w v }}.
  Proof.
    iIntros (Hi) "Hclient Hprogram Hmeasure Hp Hw".
    iDestruct (wp_fallible_pop pop dec p iv Hi with "Hprogram Hp Hw") as "[Hdec Hpop]".
    iApply (linked_execution token γ η ptr outside resident reserve effects model
      lookup missing invoke identify exception client p iv n x items w
      (reads_storage _ _ _ _ profile) Hitems).
    iApply (wp_use_result runtime owned release lookup missing invoke first w client pop
      measure dec p iv n (receiver p x) Hi with "Hclient Hmeasure Hdec [] Hpop").
    by iApply test_counted.
  Qed.
End Hit.

Section Protection.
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
  Variable effects : sequence_effects Id loc.

  Lemma protect_hit_program client dec :
    hit_program token γ η ptr outside resident o g d t interp cls mt effects client dec -∗
    hit_program token γ η ptr outside resident o g d t interp cls mt
      (protected_effects outside effects) client dec.
  Proof.
    iIntros "H". iDestruct "H" as (get splice size) "(Hclient & Hread & Hdelete)".
    iExists get, splice, size. iFrame "Hclient Hread".
    iDestruct "Hdelete" as (env r e c Hapi) "[Hdec Hprogram]".
    iExists env, r, e, c. iFrame "Hdec". iSplit; first done.
    iDestruct "Hprogram" as "(Hdispatch & Hlocked & Hsize & Hmove & Hcopy & Hresize &
      Hclear & Hdrop & Hservices)".
    rewrite /deletion_program.
    iFrame "Hdispatch Hlocked Hsize Hmove Hcopy Hresize Hclear Hservices".
    by iApply protect_entries.
  Qed.
End Protection.
