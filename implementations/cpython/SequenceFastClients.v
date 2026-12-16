From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Sequence Binding CString
  WithTemporary KeyedTemporary.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRetain ListRows ListRuntime ListSetRelease
  Fields SizeDispatch SequenceCheck TruthDispatch SequenceFast ListFast
  ReleaseCode CountedIdentity ListDeleteRelease.
From SnakeEyes.Examples.Sequence Require Import Code.

Local Open Scope Z_scope.

Section Fast.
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
  Local Notation owned := (counted_owned γ ptr).

  Lemma wp_fast_list_api (model : sequence_ops (sequence_world Id) Id loc)
      f api p q x msg w header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    ptr (sequence_class header) = sf_list f -> fast_input model w x = true ->
    fast_entries f api -∗ fast_retain f -∗ receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair api p q {{ v, cstring q msg ∗
      sequence_result runtime receiver owned p x (fast model x msg w) v }}.
  Proof.
    iIntros (Hrow Hclass Hfast) "Hapi Hnew Hp Hq Hw".
    iPoseProof (wp_fast_list token γ η ptr outside resident reserve f api p q x w
      header items Hrow Hclass with "Hapi Hnew Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & $ & [-> Hroot] & Hw)".
    iFrame "Hq". iExists (Returned x), w. iSplit; first by rewrite /fast Hfast.
    by iApply (list_root_optional with "Hroot Hw").
  Qed.

  Lemma wp_client_fast_list f client api p q x msg w header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    ptr (sequence_class header) = sf_list f ->
    fntbl_entry client (impl_client_fast api) -∗ fast_entries f api -∗ fast_retain f -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ cstring q msg ∗
      optional_ref owned (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hrow Hclass) "Hfn Hapi Hnew Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn").
    iPoseProof (wp_fast_list token γ η ptr outside resident reserve f api p q x w
      header items Hrow Hclass with "Hapi Hnew Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & $ & [-> Hroot] & Hw)".
    iFrame "Hq". by iApply (list_root_optional with "Hroot Hw").
  Qed.

  (* The retained result of the second call keeps a root throughout
     cleanup of the temporary. No deallocation callback is needed. *)
  Theorem wp_client_fast_twice_list f client api drop xdec p q x msg w header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    ptr (sequence_class header) = sf_list f ->
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ guarded_drop xdec -∗
    fast_entries f api -∗ fast_retain f -∗ receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ cstring q msg ∗
      optional_ref owned (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hrow Hclass) "Hfn Hdrop Hdec #Hapi #Hnew Hp Hq Hw".
    iAssert (⌜p = ptr x⌝)%I as %->. { by iDestruct "Hp" as "[%Hp _]". }
    iApply (wp_with_keyed_temporary client api api drop (ptr x) q with "Hfn").
    iPoseProof (wp_fast_list token γ η ptr outside resident reserve f api (ptr x) q x w
      header items Hrow Hclass with "Hapi Hnew Hp Hw") as "Hfirst".
    iApply (wp_wand with "Hfirst"). iIntros (v) "(-> & Hp & [_ Htmp] & Hw)".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hb".
    { iDestruct "Hw" as (roots pool _) "(Hseq & Hcounts & _)".
      iDestruct (sequence_root_live with "Hseq Htmp") as %Hlive.
      iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlow _].
    change (1 ≤ (ptr x).2) in Hlow.
    iRight. iExists (ptr x). iSplit; first by iPureIntro; split; [apply val_to_of_loc|lia].
    iSplitR; first by iApply wp_if_precond_alloc.
    iPoseProof (wp_fast_list token γ η ptr outside resident reserve f api (ptr x) q x w
      header items Hrow Hclass with "Hapi Hnew Hp Hw") as "Hsecond".
    iApply (wp_wand with "Hsecond"). iIntros (v) "(-> & Hp & [_ Hkeep] & Hw)".
    iSplit. { iPureIntro. exists (Some (ptr x)). split; [apply val_to_of_loc|lia]. }
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc (ptr x)) with "Hdrop").
    iPoseProof (wp_guarded_drop_rooted token γ η ptr outside resident reserve xdec x w None
      with "Hdec Htmp Hw Hkeep") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hw Hroot]".
    iFrame "Hp Hq". by iApply (list_root_optional with "Hroot Hw").
  Qed.
End Fast.
