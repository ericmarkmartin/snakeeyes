From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Reference Construction.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListBuilderRows ListNewServices ListVacant.

Local Open Scope Z_scope.

Section Publication.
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
  Local Notation public := (list_runtime token γ η ptr outside resident reserve).

  Lemma start_list_builder w err : public w err -∗ runtime w err.
  Proof.
    iIntros "Hw". iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iExists roots, pool. iFrame. iSplit; first done. by iApply start_builder_rows.
  Qed.

  (* The public construction contract asks only for the root and
     observations of the current world. No ghost update is needed. *)
  Theorem list_publish_view : ⊢ publish model runtime owned building.
  Proof.
    iIntros "!>" (kind p x items w err) "Hb Hw".
    iDestruct "Hb" as "(%Heq & Hshell & _)". destruct Heq as [-> ->].
    iDestruct "Hshell" as (header) "[Hb _]".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (ready_view effects with "Hseq Hb") as "(%Hitems & Hroot & _ & Hseq)".
    iSplit; first done. iSplitL "Hroot"; first by iFrame.
    iExists roots, pool. by iFrame.
  Qed.

  (* Transfer the entire completed allocation to the mutable public
     list representation. Other private lists must still have holes,
     so no completed row remains unaccounted for. *)
  Theorem publish_list_storage p x items w err :
    (∀ z h ss, z ≠ x -> payloads w !! z = Some (h, PrivateSlots ListPayload ss) ->
      initialized ss = None) ->
    building ListPayload p x (Some <$> items) -∗ runtime w err ==∗
    ∃ header, let after := put_payload w x header (Published ListPayload items) in
      ⌜payloads w !! x = Some (header, PrivateSlots ListPayload (Some <$> items)) ∧
        sequence_heap after = sequence_heap w ∧ storage_contents ListPayload after x = Some items⌝ ∗
      owned p x ∗ public after err.
  Proof.
    iIntros (Hothers) "Hb Hw".
    iDestruct "Hb" as "(%Heq & Hshell & Hfeature & Hdata)". destruct Heq as [_ ->].
    iDestruct "Hshell" as (header) "[Hb Hclass]".
    iDestruct "Hfeature" as (t flags Hflag) "[Htype Hflags]".
    iDestruct (builder_type_agree with "Htype Hclass") as %->.
    iDestruct "Hdata" as (base) "[Hheader Hslots]".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iAssert (⌜payloads w !! x = Some (header, PrivateSlots ListPayload (Some <$> items))⌝)%I as %Hx.
    { iDestruct "Hb" as "[_ Hfact]". by iApply (payload_lookup with "Hseq Hfact"). }
    iDestruct (close_builder_rows _ _ _ _ _ _ _ _ Hx Hothers with "Hrows") as "Hrest".
    iMod (publish_builder effects with "Hseq Hb") as "(Hseq & Hpub & Hroot & %Hafter)".
    destruct Hafter as [Hheap Hitems].
    iModIntro. iExists header. iSplit; first done. iSplitL "Hroot"; first by iFrame.
    iExists roots, pool. iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hseq Hreserve". rewrite Hheap. iFrame "Hcounts Hupper".
    iApply (update_list_row with "Hpub [Hclass Hflags Hheader Hslots] Hrest").
    iExists base, (Z.of_nat (length items)), flags. iFrame "Hclass Hflags".
    iSplit; first done. iEval (rewrite length_fmap) in "Hheader". iFrame "Hheader".
    by iApply builder_slots_full.
  Qed.
End Publication.
