From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeApi.
From SnakeEyes.Runtime Require Import Slices Length Effects Ssize.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Indexed Reference Slices ContainerSize.
From SnakeEyes.Runtime Require Import ContainerSize.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code Calls Deletion Operation ReadBounds Normalize.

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
  Local Notation owned := (tested_reference γ ptr).
  Variable x y : Id.
  Variable w after : sequence_world Id.
  Variable i : Z.

  Definition hit_reads get size : iProp Σ :=
    (container_size_spec list_size_view runtime receiver ListItems size ∗
      ∀ p iv, ⌜val_to_Z iv ssize_t = Some i⌝ -∗ receiver p x -∗ runtime w None -∗
        WP call_index get p iv {{ v, receiver p x ∗ optional_ref owned (Some y) v ∗
          runtime w None }})%I.

  (* Lend the result during deletion so its own root can rule out the
     finalizer branch when the container edge is released. *)
  Definition hit_delete splice : iProp Σ :=
    (∀ p q iv j, ⌜val_to_Z iv ssize_t = Some i⌝ -∗ ⌜val_to_Z j ssize_t = Some (i+1)%Z⌝ -∗
      receiver p x -∗ owned q y -∗ runtime w None -∗
      WP Call (Val splice) (Val <$> slice_set_args p iv j NULL_loc)
        {{ v, ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ receiver p x ∗ owned q y ∗ runtime after None }})%I.

  Definition popped : effect (sequence_world Id) Id loc :=
    λ before out final, before = w ∧ out = Returned y ∧ final = after.

  (* The strong read protects the selected identity across the splice.
     It can be the source or an independent object. The adjusted signed
     index is valid for both the read and its successor on this path. *)
  Theorem wp_pop_hit client get splice size dec p iv items n :
    val_to_Z iv ssize_t = Some n -> pop_index (length items) n = i ->
    storage_contents ListPayload w x = Some items -> at_index items i = Some y ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    hit_reads get size -∗ hit_delete splice -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ object_post runtime owned (popped w) v }}.
  Proof.
    iIntros (Hi Hindex Hitems Hhit) "Hfn [Hsize Hget] Hslice Hp Hw".
    iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
      as %(len & Hview & Hlen).
    iApply (wp_pop_steps get splice size dec p _ client iv n (length items) Hi with "Hfn").
    iApply (size_then_get runtime receiver list_size_view get splice size dec p x n w
      (length items) len _ Hview Hlen with "Hsize [Hget Hslice] Hp Hw").
    rewrite Hindex. iIntros "Hp Hw" (idx Hi').
    iPoseProof ("Hget" $! p idx with "[//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hp & Href & Hw)".
    iDestruct "Href" as (q [Hq Hnz]) "Hy".
    iDestruct (test_counted with "Hy") as "[Htest Hy]".
    iExists q. iFrame "Htest". iSplit; first done. iRight.
    iSplit; first done. iSplit.
    { iPureIntro. have [Hpos Hnext] := hit_has_successor _ _ _ Hhit.
      have Hmin : (min_int ssize_t ≤ 0)%Z by done.
      have Hbound := ssize_range (length_ssize len). rewrite /length_Z in Hlen.
      split; lia. }
    iIntros (j Hj). iPoseProof ("Hslice" $! p q idx j with "[//] [//] Hp Hy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "(%Hz & Hp & Hy & Hw)". iLeft.
    iSplit; first done. iFrame "Hp". iExists (Returned y), after.
    iSplit; first done. iFrame "Hw". iExists q. rewrite val_to_of_loc. by iFrame.
  Qed.
End Linked.
