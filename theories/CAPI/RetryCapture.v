From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects CacheProgram.
From SnakeEyes.Iris Require Import Ownership RegisteredReply RegisteredResult RegisteredRetry.
From SnakeEyes.CAPI Require Import Reference HandleTable HandleDrop RegisteredTake CountedReply
  OptionalObject ArgumentPlan PointerWrite RetryPlan.

Section Reply.
  Context {S : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable tab : table Id.
  Variable dest : loc.
  Variable old : val.
  Local Notation ordinary := (registered γ pool η).
  Local Notation single := (RegisteredResult.returned γ pool η).
  Local Notation multiple := (RegisteredRetry.returned γ pool η).

  Definition slot (saved : option Id) :=
    (⌜has_layout_loc dest void*⌝ ∗
      match saved with
      | None => ⌜has_layout_val old void*⌝ ∗ dest ↦ old
      | Some e => ∃ v,dest ↦ v ∗ ⌜val_to_loc v = Some (address tab e)⌝ ∗
                      wp_if_precond (address tab e)
      end)%I.

  Definition reply rs saved out after (frame : iProp Σ) v :=
    (slot saved ∗ frame ∗ tested tab out v ∗ multiple rs saved out after)%I.

  (* Keep the writable bytes after dropping the handle. The postcondition
     grants no pointer test, load as a reference or access to its target. *)
  Lemma slot_bytes saved :
    slot saved -∗ ⌜has_layout_loc dest void*⌝ ∗ dest ↦|void*|.
  Proof.
    iIntros "[%Hlayout Hw]". iSplit; first done. destruct saved as [e|].
    - iDestruct "Hw" as (v) "(Hv & %Hptr & _)".
      iExists v. iFrame. iPureIntro. split; last done. by eapply val_to_loc_length.
    - iDestruct "Hw" as "[%Hlen Hv]". iExists old. by iFrame.
  Qed.

  Variable release : Id -> option Id -> S -> S.

  Theorem close_saved rs saved out t frame v :
    reply rs saved out t frame v ==∗
    ⌜has_layout_loc dest void*⌝ ∗ dest ↦|void*| ∗ frame ∗ tested tab out v ∗
    single rs out (RegisteredRetry.close_saved release saved out t).
  Proof.
    iIntros "(Hword & Hframe & Htest & Hr)".
    iDestruct (slot_bytes with "Hword") as "[$ $]".
    iFrame "Hframe Htest".
    by iApply (release_saved γ pool η release with "Hr").
  Qed.

  Theorem close rs saved out t frame v :
    reply rs saved out t frame v ==∗
    ⌜has_layout_loc dest void*⌝ ∗ dest ↦|void*| ∗ frame ∗
    ordinary (close_with release out (RegisteredRetry.close_saved release saved out t),rs)
      (pending out).
  Proof.
    iIntros "H". iMod (close_saved with "H") as "($ & $ & $ & _ & Hr)".
    by iApply (release_with γ pool η release with "Hr").
  Qed.

  Variable d : plan.
  Variable api take base key : loc.
  Variable vs : list val.
  Local Notation branch := (RetryPlan.branch d api take dest base key vs).
  Local Notation call := (Call (Val api) (Val <$> (argument vs <$> arguments d))).
  Local Notation index := (base offset{void*}ₗ position d).

  (* An immediate result preserves every byte of the output cell. It
     does not test the old bytes or grant any new rights over them. *)
  Theorem hit rs x t frame v :
    slot None -∗ frame -∗ tested tab (Returned x) v -∗ single rs (Returned x) t -∗
    branch (reply rs None (Returned x) t frame) v.
  Proof.
    iIntros "Hslot Hframe [%Hv Htest] Hr".
    have Hp : Persistent (wp_if_precond (address tab x)).
    { unfold wp_if_precond. destruct (address tab x).1; apply _. }
    iDestruct "Htest" as "#Ht". iLeft. iSplitR.
    - have Hnz := nonnull tab x. iExists (address tab x). by iFrame "#".
    - iFrame "Hslot Hframe". iSplitR; first by iFrame "#". by iSplit.
  Qed.

  (* The transferred reference and the cell containing it are kept
     across the second call, including an exception from that call. *)
  Theorem retry rs e mid out t frame v :
    transfers (S:=S) γ pool η tab take -∗
    slot None -∗ tested tab (Raised e) v -∗ single rs (Raised e) mid -∗
    (ordinary (mid,register rs (Some e)) None -∗
      writes index (val_of_loc key) (WP call {{ r,
        frame ∗ tested tab out r ∗ single (register rs (Some e)) out t }})) -∗
    branch (reply rs (Some e) out t frame) v.
  Proof.
    iIntros "Htake (%Hloc & %Hwidth & Hp) [%Hv _] [_ Hw] Hretry".
    iRight. iSplitR.
    { iExists NULL_loc. iSplit; first done. iApply wp_if_precond_null. }
    iPoseProof (wp_take γ pool η tab take mid rs (Some e) with "Htake Hw") as "H".
    iApply (wp_wand with "H"). iIntros (u) "[Hu Hw]".
    iDestruct "Hu" as (obj [Hu Hnz]) "[-> [He Htest]]".
    iSplit; first by iPureIntro; apply val_to_loc_length; eauto.
    iSplitL "Hp"; first by iExists old; iFrame.
    iIntros "_ Hp". iDestruct ("Hretry" with "Hw") as "($ & $ & Hwrite)".
    iIntros "Hloc Hname". iApply (wp_wand with "(Hwrite Hloc Hname)").
    iIntros (r) "($ & $ & Hr)". iSplitL "Hp Htest".
    - iSplit; first done. iExists u. by iFrame.
    - by iFrame.
  Qed.
End Reply.
