From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Reference Construction.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListBuilderRows ListNewServices ListVacant
  ListFillCounts ListFill ListSetRelease.

Local Open Scope Z_scope.

Section Install.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (builder_rows token γ η ptr).
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (storage_construction effects).
  Local Notation shell := (builder_shell γ η ptr).
  Local Notation building := (list_building token ptr shell).

  Lemma previous_optional old w :
    previous_root γ old -∗ runtime w None -∗
    optional_ref owned old (slot_value ptr old) ∗ runtime w None.
  Proof.
    destruct old as [old|].
    - apply rows_root_optional.
    - iIntros "_ $". iPureIntro. by apply (slot_pointer ptr None).
  Qed.

  Theorem list_install_storage : ⊢ list_install model runtime ptr shell owned.
  Proof.
    iIntros "!>" (x slots i y old q w Hindex) "Hb Hy Hw".
    iDestruct "Hb" as (header) "[Hb Htype]".
    iDestruct "Hy" as (v [Hv Hnz]) "[-> Hy]".
    rewrite val_to_of_loc in Hv. injection Hv as ->.
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iAssert (⌜payloads w !! x = Some (header, PrivateSlots ListPayload slots) ∧
      slots_live w slots⌝)%I as %[Hrow Hlive].
    { iDestruct "Hb" as "[_ Hfact]".
      iDestruct (payload_lookup with "Hseq Hfact") as %Hrow.
      iDestruct (payload_live with "Hseq Hfact") as %Hlive. done. }
    iAssert (⌜object_at (sequence_heap w) x
      (sequence_record header (PrivateSlots ListPayload slots)) ∧ y ∈ roots⌝)%I as %[Hx Hy].
    { iDestruct "Hseq" as "(%Hconsistent & Hstore & _)".
      iSplit; first by iPureIntro; apply Hconsistent. by iApply (root_present with "Hstore Hy"). }
    iDestruct (sequence_root_live with "Hseq Hy") as %Hy_live.
    have Hwritten := updated_slots_live w slots i y Hlive Hy_live.
    iDestruct (transfer_fill ptr outside _ _ _ y _ _ _ _ Hx Hindex Hy
      with "Hcounts Hupper") as "[Hcounts Hupper]".
    iMod (fill_builder effects _ _ _ _ _ _ _ _ _ y _ Hindex with "Hseq Hb Hy")
      as "(Hseq & Hb & Hold & _)".
    set mid := put_payload w x header (PrivateSlots ListPayload (replace_at slots i (Some y))).
    iModIntro. iExists mid. iSplit.
    { iPureIntro. split; first done. exists header, slots. split; first done.
      split; first by eapply replace_at_length. done. }
    iSplitL "Hb Htype"; first by iExists header; iFrame.
    iApply (previous_optional with "Hold"). iExists (exchanged roots y old), pool.
    iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hseq Hcounts Hupper Hreserve". by iApply (update_builder_row _ _ _ _ _ _ _ _ _ Hrow).
  Qed.
End Install.
