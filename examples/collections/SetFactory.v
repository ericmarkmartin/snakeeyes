From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize TemporarySize
  Collections SetStorage SetFactory SetCount FactoryMeasure.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Reference Stack Size ContainerSize Collections TemporarySize.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Factory.
  Context `{!refinedcG Σ, Countable Id}.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned payload_receiver : loc -> Id -> iProp Σ.
  Local Notation model := (factory classes target memory_error base).
  Local Notation maximum := (max_int ssize_t).
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation new frozen := (set_new_spec model runtime receiver owned frozen).
  Implicit Types (w after : state) (frozen : bool).

  Lemma wp_fresh frozen client make w :
    prepared classes target w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ runtime w None -∗
    WP call_ptr client NULL_loc {{ v, optional_ref owned (Some target) v ∗
      runtime (allocate classes target w frozen) None }}.
  Proof.
    iIntros (Hgiven) "Hfn Hmake Hw".
    iPoseProof (wp_set_new_client model runtime receiver owned frozen client make NULL_loc None w
      with "Hfn Hmake [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "[_ H]".
    iDestruct "H" as (out after Hstep) "H".
    apply (create_at _ _ _ _ _ _ Hgiven) in Hstep as [-> ->]. done.
  Qed.

  Lemma wp_exhausted frozen client make w :
    ~ Runtime.SetFactory.fresh target w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ runtime w None -∗
    WP call_ptr client NULL_loc {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime w (Some memory_error) }}.
  Proof.
    iIntros (Hused) "Hfn Hmake Hw".
    iPoseProof (wp_set_new_client model runtime receiver owned frozen client make NULL_loc None w
      with "Hfn Hmake [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "[_ H]".
    iDestruct "H" as (out after Hstep) "H".
    apply (exhausted_at _ _ _ _ _ _ Hused) in Hstep as [-> ->]. done.
  Qed.

  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation read := (container_size_spec view runtime payload_receiver SetEntries).
  Local Notation loan := (object_loan payload_receiver owned wp_if_precond).

  Lemma wp_fresh_size frozen client make size drop w after :
    prepared classes target w ->
    (forall last, release target None (allocate classes target w frozen) last <-> last = after) ->
    fntbl_entry client (set_size_client frozen make size drop) -∗
    new frozen make -∗ read size -∗ decref_spec runtime owned release drop -∗ loan -∗
    runtime w None -∗
    WP call_ptr client NULL_loc {{ v, ⌜val_to_Z v ssize_t = Some 0⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hgiven Hrelease) "Hfn Hmake Hread Hdrop Hloan Hw".
    destruct (measure_fresh classes target memory_error base maximum release w frozen after
      ltac:(done) Hgiven Hrelease) as [Hview [n [Hn Hexact]]].
    iPoseProof (wp_set_new_size_client model runtime receiver owned payload_receiver view release frozen
      client make size drop NULL_loc None w Hview
      with "Hfn Hmake Hread Hdrop Hloan [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H". iDestruct "H" as (last Hstep) "[_ Hw]".
    apply Hexact in Hstep as [-> ->]. iFrame. by rewrite -Hn.
  Qed.

  (* Once exhaustion is known there is no need to assume any contracts
     for the size or release functions. The client never calls them. *)
  Lemma wp_exhausted_size frozen client make size drop w :
    ~ Runtime.SetFactory.fresh target w ->
    fntbl_entry client (set_size_client frozen make size drop) -∗
    new frozen make -∗ runtime w None -∗
    WP call_ptr client NULL_loc {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      runtime w (Some memory_error) }}.
  Proof.
    iIntros (Hused) "Hfn #Hmake Hw".
    have Hbody : set_size_client frozen make size drop = measure_temporary make size drop
      by destruct frozen.
    iEval (rewrite Hbody) in "Hfn". iApply (wp_measure_temporary with "Hfn").
    iPoseProof ("Hmake" $! NULL_loc None w with "[] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "[_ H]".
    iDestruct "H" as (out last Hstep) "H".
    apply (exhausted_at _ _ _ _ _ _ Hused) in Hstep as [-> ->].
    iDestruct "H" as "[%Hnull Hw]".
    iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
    iLeft. by iFrame.
  Qed.
End Factory.
