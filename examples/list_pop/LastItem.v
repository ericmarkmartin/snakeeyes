From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeApi.
From SnakeEyes.Runtime Require Import Slices Length Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Indexed Reference Slices.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Code Calls Deletion Operation ReadBounds Linked
  Normalize DeleteTail.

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
  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.

  (* Keep the strong result through the call that removes its own
     incoming edge. It is independent of the original argument. *)
  Theorem wp_pop_self client get splice size dec p iv :
    val_to_Z iv ssize_t = Some (-1)%Z ->
    storage_contents ListPayload w x = Some [a;b;x] ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    pop_reads token γ η ptr outside resident reserve effects get size 2 -∗
    delete_tail runtime receiver splice x a b header w -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      object_post runtime owned (pop_self x a b header w w) v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hread Hslice Hp Hw".
    iDestruct (list_size_represented _ _ _ _ _ _ _ _ _ _ _ Hitems with "Hw")
      as %(len & Hview & Hlen).
    iDestruct (linked_reads with "Hread") as "[Hsize Hget]".
    iApply (wp_pop_steps get splice size dec p _ client iv _ 3 Hi with "Hfn").
    iApply (size_then_get runtime receiver list_size_view get splice size dec p x
      (-1)%Z w 3 len _ Hview Hlen with "Hsize [Hget Hslice] Hp Hw").
    iIntros "Hp Hw" (i Hi'). iPoseProof ("Hget" $! p i [a;b;x] x w with "[//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hstep) "H".
    inversion Hstep as [y Hhit|e last Hmiss]; last discriminate. subst out after.
    injection Hhit as <-. iDestruct "H" as "(_ & Href & Hw)".
    iDestruct "Href" as (q [Hq Hnz]) "Hy".
    iDestruct (test_counted with "Hy") as "[Htest Hy]".
    iExists q. iFrame "Htest". iSplit; first done. iRight.
    iSplit; first done. iSplit; first done. iIntros (j Hj).
    iPoseProof ("Hslice" $! p i j with "[//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "(%Hz & Hp & Hw)". iLeft.
    iSplit; first done. iFrame "Hp". iExists (Returned x), (shortened x a b header w).
    iSplit; first done. iFrame "Hw". iExists q. rewrite val_to_of_loc. by iFrame.
  Qed.
End Linked.
