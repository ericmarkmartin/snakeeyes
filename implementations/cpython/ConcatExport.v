From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferExports BufferAccess.
From SnakeEyes.Iris Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Ssize BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask
  ByteArrayConcatLength ByteArrayConcatSpan.

Local Open Scope Z_scope.

Section Export.
  Context `{!refinedcG Σ} {Id B T : Type}.
  Variable ptr : Id -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T Id B -> iProp Σ.
  Variable ticket : T -> export_view Id B -> iProp Σ.
  Local Notation fields := (view_fields ptr start auxiliary).
  Variable x : Id.
  Variable b : B.
  Variable n : Z.
  Variable readonly : bool.

  Definition concat_export p :=
    (∃ i, ⌜provider i = x ∧
      contents i = byte_buffer b n readonly 0⌝ ∗
      active fields ticket p i)%I.

  Lemma concat_export_length p :
    concat_export p -∗ ac_length p n ∗
      (ac_length p n -∗ concat_export p).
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
  Lemma concat_export_span p fraction (xs : list byte) :
    n = Z.of_nat (length xs) ->
    concat_export p -∗ start b ↦{fraction} scan_bytes xs -∗
    ac_span p (fraction, start b) xs ∗
      (ac_span p (fraction, start b) xs -∗
        concat_export p ∗ start b ↦{fraction} scan_bytes xs).
  Proof.
    iIntros (Hlen) "(%i & %Hshape & Hfields & Hticket) Hbytes".
    iEval (rewrite /view_fields (proj2 Hshape) Hlen) in "Hfields".
    iDestruct "Hfields" as "(#Hp & Hlength & Hnz & Howner & Hptr & Hrest)".
    iDestruct "Hlength" as (v [Hal Hv]) "Hv".
    iDestruct "Hptr" as (u [Hap Hu]) "Hu".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbounds".
    iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[aid Ha].
    change (val_to_loc u = Some (start b)) in Hu.
    destruct (val_of_to_loc _ _ Hu) as [->|[_ Hnull]]; last by rewrite Hnull in Ha.
    iSplitL "Hv Hu Hbytes".
    { rewrite /ac_span /=. iFrame "Hbytes". iSplitL "Hv".
      - iFrame "Hp". iSplit; first done. iExists v. by iFrame.
      - by iFrame. }
    iIntros "(( _ & %Hl & (%z & %Hz & Hz)) & [%Hb Hb] & Hbytes)".
    iFrame "Hbytes". iExists i. iSplit; first done. iFrame "Hticket".
    rewrite /view_fields (proj2 Hshape) Hlen. iFrame "Hp Hnz Howner Hrest".
    iSplitL "Hz"; first by iExists z; iFrame.
    iExists (val_of_loc (start b)). iFrame. iPureIntro.
    split; first done. apply val_to_of_loc.
  Qed.
End Export.
