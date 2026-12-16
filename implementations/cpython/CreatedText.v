From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UnicodeAllocation CharData.

Local Open Scope Z_scope.

Section Creation.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* A successful construction publishes initialized text and transfers
     its reference. Failure installs an exception without publishing. *)
  Definition created_text data w p :=
    (∃ x after, ⌜p.2 ≠ 0 ∧ build model data w (Returned x) after⌝ ∗
      owned p x ∗ runtime after None)%I.

  Definition unavailable_text data w :=
    (∃ err after, ⌜make_text model data w (Raised err) after⌝ ∗ runtime after (Some err))%I.

  Lemma created_text_post data w p :
    created_text data w p -∗
    object_post runtime owned (build model data w) (val_of_loc p).
  Proof.
    iDestruct 1 as (x after [Hnz Hbuild]) "[Hx Hw]".
    iExists (Returned x), after. iSplit; first done. iFrame "Hw". iExists p.
    iFrame. iPureIntro. by rewrite val_to_of_loc.
  Qed.

  Lemma unavailable_text_post data w :
    unavailable_text data w -∗
    object_post runtime owned (build model data w) (val_of_loc NULL_loc).
  Proof.
    iDestruct 1 as (err after Hbuild) "Hw". iExists (Raised err), after.
    iSplit; first by iPureIntro; split. iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.

  Lemma character_space_mono api p n (R S : iProp Σ) :
    character_space api p n R -∗ (R -∗ S) -∗ character_space api p n S.
  Proof.
    iIntros "[$ Hdata] Hnext Hkind".
    iApply (wp_wand with "(Hdata Hkind)"). iIntros (v) "Hdest".
    iDestruct "Hdest" as (q Hq) "[Hq Hclose]". iExists q. iFrame "Hq".
    iSplit; first done. iIntros (x Hx) "Hq".
    iApply "Hnext". by iApply ("Hclose" with "[] Hq").
  Qed.
End Creation.
