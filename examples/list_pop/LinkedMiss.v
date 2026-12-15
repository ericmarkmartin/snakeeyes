From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Indexed Array Reference ContainerSize.
From SnakeEyes.CPython Require Import ListSizeApi.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code Calls Normalize ReadBounds Linked.

Section Miss.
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
  Variable effects : sequence_effects Id loc.
  Local Notation owned := (tested_reference γ ptr).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).

  Definition miss_post p x w v : iProp Σ :=
    (⌜val_to_loc v = Some NULL_loc⌝ ∗ receiver p x ∗ ∃ e after,
      ⌜on_index_error effects OutOfBounds w e after⌝ ∗ runtime after (Some e))%I.

  Lemma read_missed get splice dec p x w items i :
    storage_contents ListPayload w x = Some items -> at_index items i = None ->
    read_position (storage_arrays effects) runtime receiver owned alive address get i -∗
    receiver p x -∗ runtime w None -∗ get_step splice dec p (miss_post p x w) get i.
  Proof.
    iIntros (Hitems Hmiss) "Hread Hp Hw". iIntros (iv Hi).
    iPoseProof ("Hread" $! p iv items x w with "[//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hread) "H".
    inversion Hread as [y Hhit|e w' _ Herror]; first congruence. subst.
    iDestruct "H" as "(_ & %Hnull & Hw)".
    iExists NULL_loc. iSplit; first done. iSplitR; first by iApply wp_if_precond_null.
    iLeft. iSplit; first done. iSplit; first by rewrite val_to_of_loc.
    iFrame "Hp". iExists e, after. by iFrame.
  Qed.

  (* No entries for splice or release, and no slice or finalizer
     contract, are needed along this path. *)
  Theorem wp_linked_pop_miss client get splice size dec p iv n x items w :
    val_to_Z iv ssize_t = Some n -> storage_contents ListPayload w x = Some items ->
    at_index items (pop_index (length items) n) = None ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size (pop_index (length items) n) -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ miss_post p x w }}.
  Proof.
    iIntros (Hi Hitems Hmiss) "Hclient Hreads Hp Hw".
    iDestruct (linked_reads with "Hreads") as "[#Hsize Hget]".
    iPoseProof (read_missed get splice dec p x w items _ Hitems Hmiss with "Hget") as "Hnext".
    iApply (wp_pop_steps get splice size dec p _ client iv n (length items) Hi with "Hclient").
    iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
      as %(len & Hview & Hlen).
    by iApply (size_then_get runtime receiver list_size_view get splice size dec p x n w _ _ _
      Hview Hlen with "Hsize Hnext Hp Hw").
  Qed.
End Miss.
