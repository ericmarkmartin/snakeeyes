From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary GC.
From SnakeEyes.Examples.GC Require Import Proof.
From SnakeEyes.CPython Require Import GCObserveBits GCParticipation GCObserve.

Section Representation.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : gc_state W -> option E -> iProp Σ.
  Variable model : gc_model W O.
  Variable receiver : loc -> O -> iProp Σ.

  (* The contract of a non-null tp_is_gc only concerns the inquiry and
     its effects. It need not know which bit the outer call will read. *)
  Definition participation_view : iProp Σ :=
    (□ ∀ p x s err, receiver p x -∗ runtime s err -∗
       gc_probe p (λ b, ∃ after, ⌜protocol model x s b after⌝ ∗
         receiver p x ∗ runtime after err))%I.

  Definition header_view field : iProp Σ :=
    (□ ∀ p x s after err, ⌜protocol model x s true after⌝ -∗
       receiver p x -∗ runtime after err -∗
       ∃ k, ⌜bit_value field k = inspect field true (header model (payload after) x)⌝ ∗
         bit_cell field p k ∗ (bit_cell field p k -∗ receiver p x ∗ runtime after err))%I.

  Lemma wp_observe_api field api e test as_gc :
    observation_entries field api e test as_gc -∗ participation_view -∗
    header_view field -∗ observe_api runtime model receiver field api.
  Proof.
    iIntros "#Hentries #Hprobe #Hbit !>" (p x s err) "Hp Hs".
    iApply (wp_gc_observe _ _ _ _ _ _
      (λ answer, (receiver p x ∗ ∃ after,
         ⌜observe model field x s answer after⌝ ∗ runtime after err)%I) with "Hentries").
    iApply (gc_probe_mono with "(Hprobe Hp Hs)").
    iIntros (participates) "H". iDestruct "H" as (after Hstep) "[Hp Hs]".
    destruct participates.
    - iDestruct ("Hbit" $! p x s after err with "[] Hp Hs") as (k Hk) "[Hcell Hclose]"; first done.
      iExists k. iFrame. iIntros "Hcell".
      iDestruct ("Hclose" with "Hcell") as "[Hp Hs]". iFrame "Hp".
      iExists after. iFrame. iPureIntro. by exists true.
    - rewrite /after_inquiry. iFrame "Hp". iExists after. iFrame.
      iPureIntro. by exists false.
  Qed.

  Theorem wp_observe_client field client api e test as_gc :
    fntbl_entry client (observe_client field api) -∗
    observation_entries field api e test as_gc -∗ participation_view -∗
    header_view field -∗ observe_api runtime model receiver field client.
  Proof.
    iIntros "Hclient Hentries Hprobe Hbit". iApply (wp_observation with "Hclient").
    by iApply (wp_observe_api with "Hentries Hprobe Hbit").
  Qed.
End Representation.
