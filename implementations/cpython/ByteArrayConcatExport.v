From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Ssize BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask
  ByteArrayHeap ByteArrayConcatLength ByteArrayConcatSpan.

Local Open Scope Z_scope.

Section Export.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Local Notation fields := (view_fields ptr id (array_auxiliary d)).
  Local Notation ticket := (export_ticket γ κ).

  Definition ac_export p x :=
    (∃ i, ⌜provider i = x ∧
      contents i = byte_buffer (array_address d x) (array_length d x) false 0⌝ ∗
      active fields ticket p i)%I.

  Lemma ac_export_length p x :
    ac_export p x -∗ ac_length p (array_length d x) ∗
      (ac_length p (array_length d x) -∗ ac_export p x).
  Proof.
    iIntros "(%i & %Hshape & Hfields & Hticket)".
    iEval (rewrite /view_fields (proj2 Hshape)) in "Hfields".
    iDestruct "Hfields" as "(#Hp & (%v & [%Hal %Hv] & Hv) & Hrest)".
    iSplitL "Hv".
    { iFrame "Hp". iSplit; first done. iExists v. by iFrame. }
    iIntros "[_ [%Hl (%u & %Hu & Hu)]]". iExists i. iSplit; first done.
    iFrame "Hticket". rewrite /view_fields (proj2 Hshape). iFrame "Hp Hrest".
    iExists u. by iFrame.
  Qed.

  (* Source storage belongs to the caller independently of export
     metadata. A zero-length span still witnesses a live allocation. *)
  Lemma ac_export_span p x fraction (xs : list byte) :
    array_length d x = Z.of_nat (length xs) ->
    ac_export p x -∗ array_address d x ↦{fraction} scan_bytes xs -∗
    ac_span p (fraction, array_address d x) xs ∗
      (ac_span p (fraction, array_address d x) xs -∗
        ac_export p x ∗ array_address d x ↦{fraction} scan_bytes xs).
  Proof.
    iIntros (Hlen) "(%i & %Hshape & Hfields & Hticket) Hbytes".
    iEval (rewrite /view_fields (proj2 Hshape) Hlen) in "Hfields".
    iDestruct "Hfields" as "(#Hp & Hlength & Hnz & Howner & Hptr & Hrest)".
    iDestruct "Hlength" as (v [Hal Hv]) "Hv".
    iDestruct "Hptr" as (u [Hap Hu]) "Hu".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbounds".
    iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[aid Ha].
    change (val_to_loc u = Some (array_address d x)) in Hu.
    destruct (val_of_to_loc _ _ Hu) as [->|[_ Hnull]]; last by rewrite Hnull in Ha.
    iSplitL "Hv Hu Hbytes".
    { rewrite /ac_span /=. iFrame "Hbytes". iSplitL "Hv".
      - iFrame "Hp". iSplit; first done. iExists v. by iFrame.
      - by iFrame. }
    iIntros "(( _ & %Hl & (%z & %Hz & Hz)) & [%Hb Hb] & Hbytes)".
    iFrame "Hbytes". iExists i. iSplit; first done. iFrame "Hticket".
    rewrite /view_fields (proj2 Hshape) Hlen. iFrame "Hp Hnz Howner Hrest".
    iSplitL "Hz"; first by iExists z; iFrame.
    iExists (val_of_loc (array_address d x)). iFrame. iPureIntro.
    split; first done. apply val_to_of_loc.
  Qed.
End Export.
