From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Reference Construction.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListBuilderRows ListNewServices ListVacant
  Increment CountWord LinkCounts SequenceCheck SizeDispatch.

Local Open Scope Z_scope.

Section Registration.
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
  Local Notation cls := (family_class effects ListPayload).

  Lemma empty_list_record n :
    sequence_record (fresh_header effects ListPayload)
      (PrivateSlots ListPayload (vacant n)) = ObjectRecord cls Ordinary ∅ [].
  Proof.
    have Hempty : @occupied Id (vacant n) = [].
    { rewrite /vacant. induction (Z.to_nat n); done. }
    by rewrite /sequence_record /fresh_header /= Hempty.
  Qed.

  (* The allocator chooses a fresh identity. The static list type
     carries a fractional share of its saturated reference count. *)
  Definition list_registered w p :=
    (∃ x flags, ⌜p = ptr x ∧ sequence_heap w !! x = None ∧ outside x = 0%nat ∧
        is_class (sequence_heap w) cls ∧ feature flags (1 ≪ 25) = true⌝ ∗
      low_count p 1 ∗ upper_half p ∗ object_type p (ptr cls) ∗
      type_flags (ptr cls) flags ∗ low_count (ptr cls) (max_int u32) ∗ runtime w None)%I.

  Theorem list_register_storage : ⊢ list_register model runtime ptr shell list_registered.
  Proof.
    iIntros "!>" (w p n Hn) "Hinput".
    iDestruct "Hinput" as (x flags [-> [Hfresh [Houtside [Hclass Hflag]]]])
      "(Hlo & Hhi & Htype & Hflags & Hsat & Hw)".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iAssert (⌜heap_closed (sequence_heap w) ∧ (∀ y, y ∈ roots -> live (sequence_heap w) y) ∧
      payloads w !! x = None⌝)%I as %[Hclosed [Hroots Habsent]].
    { iDestruct "Hseq" as "(%Hconsistent & (%Hclosed & %Hroots & _) & _)".
      iPureIntro. split; first done. split; first done.
      destruct (payloads w !! x) as [[h phase]|] eqn:Hx; last done.
      have Hobj := Hconsistent _ _ _ Hx. rewrite /object_at Hfresh in Hobj. done. }
    iDestruct (link_counts ptr outside _ _ _ _ [] Hclosed Hroots Hfresh Houtside
      ltac:(intros z; rewrite /= multiplicity_empty; lia) Hclass with "Hcounts Hlo Hsat") as "Hcounts".
    have Hroots' : roots_after_link roots x [] = roots ⊎ {[+ x +]}.
    { rewrite /roots_after_link /=. apply gmultiset_eq. intros z.
      by rewrite !multiplicity_disj_union multiplicity_difference multiplicity_empty Nat.sub_0_r. }
    iEval (rewrite Hroots') in "Hcounts".
    iMod (create_builder effects _ _ _ _ _ ListPayload _ Hn Hfresh Hclass with "Hseq")
      as "(Hseq & Hbuilder & _)".
    set header := fresh_header effects ListPayload.
    set after := put_payload w x header (PrivateSlots ListPayload (vacant n)).
    iDestruct (builder_type_split with "Htype") as "[Htype Hclass]".
    iModIntro. iExists x, after. iSplit; first done.
    iSplitL "Hbuilder Htype"; first by iExists header; iFrame.
    iSplitL "Hclass Hflags"; first by iExists (ptr cls), flags; iFrame.
    iExists (roots ⊎ {[+ x +]}), pool. iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hseq Hreserve".
    iSplitL "Hcounts".
    { by rewrite /after /header /put_payload /= empty_list_record. }
    iSplitL "Hhi Hupper".
    { rewrite /upper_words /after /put_payload /= big_sepM_insert; last done. by iFrame. }
    by iApply (start_builder_row _ _ _ _ _ _ _ _ Habsent).
  Qed.
End Registration.
