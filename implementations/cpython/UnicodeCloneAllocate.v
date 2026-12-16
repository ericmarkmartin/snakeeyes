From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeData UnicodeAllocation UnicodeAllocator
  UnicodeRecord UnicodeJoinFrame UnicodeJoinSource UnicodeJoinAllocate UnicodeCloneMove
  UnicodeClone UnicodeCloneStorage MemCopyModel.

Local Open Scope Z_scope.

Section Fresh.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ) (Φ : val -> iProp Σ).

  Definition clone_entries e f ascii links x target :=
    (uj_read_api e ascii (clone_kind f) ∗
      data_entries (clone_data f) links (ui_path x) ∗
      data_entries (clone_data f) links target ∗
      fntbl_entry (clone_memcpy f) memcpy_body)%I.

  Lemma clone_plan e f ascii links p x target R K Φ :
    clone_entries e f ascii links x target -∗ uj_source p x -∗
    uj_allocate (uj_new e) (ui_length x) (ui_class x) R K -∗
    ((uj_source p x -∗ R -∗ Φ (val_of_loc NULL_loc)) ∧
     (∀ q, clone_access f links x -∗ data_entries (clone_data f) links target -∗
       uj_source p x -∗ K q -∗
       clone_move f p q (ui_length x) (ui_class x) (Φ (val_of_loc q)))) -∗
    clone_work e f p Φ.
  Proof.
    iIntros "(#Hread & Hsrc & Hdst & Hcopy) Hinput Hmake Hnext".
    iPoseProof "Hread" as "(#Hlength & _ & _ & #Hkind)".
    iExists (uj_source p x), (ui_length x), (ui_class x), R, K.
    iFrame "Hinput Hmake". iSplitR; first by iApply (uj_source_length with "Hlength").
    iSplitR; first by iApply (uj_source_limit with "Hread").
    iSplit.
    - by iDestruct "Hnext" as "[$ _]".
    - iDestruct "Hnext" as "[_ Hnext]". iIntros (q) "Hinput HK".
      by iApply ("Hnext" with "[$Hsrc $Hkind $Hcopy] Hdst Hinput HK").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition clone_allocated new x K q :=
    (⌜ui_length x ≤ allocation_limit (ui_class x)⌝ ∗
      new_owner token new q (ui_class x) (ui_length x) ∗ K q)%I.

  Definition clone_result new p x R K r :=
    (uj_source p x ∗ unicode_space R (λ q, clone_output token new q x ∗ K q) r)%I.

  Lemma clone_fresh e f ascii links new p x R K :
    clone_entries e f ascii links x (CompactData (class_ascii (ui_class x))) -∗
    uj_source p x -∗
    uj_allocate (uj_new e) (ui_length x) (ui_class x) R (clone_allocated new x K) -∗
    clone_work e f p (clone_result new p x R K).
  Proof.
    iIntros "Hcode Hsrc Halloc".
    iApply (clone_plan with "Hcode Hsrc Halloc"). iSplit.
    - iIntros "Hsrc HR". iFrame "Hsrc". iLeft. iFrame. by iPureIntro; apply val_to_of_loc.
    - iIntros (q) "Haccess Hdata Hinput (%Hfit & Howner & HK)".
      iApply (clone_created _ _ _ _ _ _ _ _ Hfit with "Haccess Hdata Hinput Howner").
      iIntros "Hinput (Hreceipt & (#Hb & Hfields & Htail) & Hbytes)".
      iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[i Hi].
      iFrame "Hinput". iRight. iExists q. iSplit.
      { iPureIntro. split; first done. by intros ->. }
      iSplitR.
      { iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia. }
      by iFrame "Hb ∗".
  Qed.
End Fresh.
