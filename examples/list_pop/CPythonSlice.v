From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion ListClearFrame ListResizeFrame ListSliceFrame ListSliceApi
  ListSliceMemory ReleaseCode.
From SnakeEyes.Examples.ListPop Require Import Linked Deletion.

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

  (* The same count and deallocator entries serve Py_XDECREF inside
     the slice helper and Py_DecRef in the rollback and caller paths. *)
  Definition pop_deletion splice dec : iProp Σ :=
    (∃ env r e c, ⌜sl_resize e = resize_api r ∧ cl_xdecref c = sl_xdecref e⌝ ∗
      fntbl_entry dec (impl_Py_DecRef (sl_xdecref e)) ∗
      deletion_program token γ η ptr outside resident o g d t interp cls mt
        effects env r e c splice)%I.

  (* These obligations explain the implementation's possible effects
     in the supplied slice model, including a failing resize and the
     finalizer of a displaced item. *)
  Record deletion_profile : Prop := {
    signed_storage : signed_blocks token;
    reads_storage : arrays model = storage_arrays effects;
    nonfinal : ∀ z w, on_item_release effects z w w;
    cleanup_one : ∀ z mid after, on_item_release effects z mid after ->
      Slices.cleanup model [z] mid after;
    reserve_failure : ∀ x w pool,
      Slices.resize_error model x w (selected_error interp pool) w
  }.

  Theorem installed_deletion splice dec :
    deletion_profile -> pop_deletion splice dec -∗
    pop_cleanup token γ η ptr outside resident reserve effects dec ∗
    delete_one model runtime receiver splice.
  Proof.
    iIntros ([Hsigned Hmodel Hsame Hcleanup Hfailure]) "H".
    iDestruct "H" as (env r e c [Hresize Hdrop]) "[Hdec Hprogram]".
    iPoseProof (install_deletion token γ η ptr outside resident o g d t interp cls mt
      effects model env r e c splice Hfailure with "Hprogram") as "Hentries".
    iDestruct "Hentries" as "(Hslice & Hresize & Hmemory & Hclear & Hfree & #Hrelease)".
    iSplitL "Hdec".
    - iExists (sl_xdecref e). by iFrame "Hdec Hrelease".
    - iApply (wp_delete_one token γ η ptr outside resident reserve effects model env r e c
        splice Hmodel Hsame Hcleanup Hsigned Hresize Hdrop).
      by iFrame "Hslice Hresize Hmemory Hclear Hfree Hrelease".
  Qed.
End Installed.
