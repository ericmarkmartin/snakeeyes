From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText Memory.
From SnakeEyes.CAPI Require Import Unary WideText Memory.
From SnakeEyes.CPython Require Import MemoryGC UCS4Code UCS4Entry UCS4Frame
  UCS4Worker UCS4Api.

Section Copy.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* PyMem_Malloc supplies the actual block. This obligation just
     records its successful allocation in the abstract world. *)
  Definition ucs_commit :=
    (□ ∀ w x s, ⌜string_view (strings model) w x s⌝ -∗ runtime w None -∗
      |==> ∃ after, ⌜allocate model UCS4 (terminated s) w (Returned tt) after⌝ ∗
        runtime after None)%I.

  Lemma ucs_commit_same :
    (∀ w x s, string_view (strings model) w x s ->
      allocate model UCS4 (terminated s) w (Returned tt) w) ->
    ⊢ ucs_commit.
  Proof.
    intros Hsame. iIntros "!>" (w x s Hs) "Hw". iModIntro. iExists w. iFrame.
    iPureIntro. by eapply Hsame.
  Qed.

  Definition ucs_nomemory e :=
    (□ ∀ w x s, ⌜string_view (strings model) w x s⌝ -∗ runtime w None -∗
      WP Call (Val (uc_nomem e)) [] {{ _,
        ∃ err after, ⌜allocate model UCS4 (terminated s) w (Raised err) after⌝ ∗
          runtime after (Some err) }})%I.

  Theorem wp_ucs4_copy_api e links api core :
    fntbl_entry api (impl_PyUnicode_AsUCS4Copy core) -∗
    fntbl_entry core (ucs_body e) -∗ ucs_rows model runtime receiver e links -∗
    malloc_api (aligned_ticket token) MemDomain (uc_malloc e) -∗
    ucs_commit -∗ ucs_nomemory e -∗ copy_api model runtime receiver (token MemDomain) api.
  Proof.
    iIntros "#Hfn #Hcore #Hrows #Hmalloc #Hcommit #Hoom !>" (h x s w Hs) "Hh Hw".
    iDestruct ("Hrows" $! h x s w with "[//] Hh Hw") as (path width) "[Hrow Hclose]".
    iApply wp_fupd. iApply (wp_PyUnicode_AsUCS4Copy with "Hfn").
    iApply (wp_as_ucs4_alloc token with "Hcore Hrow []"); first by iIntros "_".
    iSplit.
    - iIntros "Hrow". iDestruct ("Hclose" with "Hrow") as "[Hh Hw]".
      iPoseProof ("Hoom" $! w x s with "[//] Hw") as "Hfail".
      iApply (wp_wand with "Hfail"). iIntros (r) "(%err & %after & %Hfail & Hw)".
      iModIntro. iFrame "Hh". iExists (Raised err), after. iFrame.
      iSplit; last by iPureIntro; apply val_to_of_loc.
      iPureIntro. rewrite /copy (proj1 Hs). by exists (Raised err), after.
    - iIntros (p) "Hrow Howned". iDestruct ("Hclose" with "Hrow") as "[Hh Hw]".
      iMod ("Hcommit" $! w x s with "[//] Hw") as (after Hdone) "Hw". iModIntro.
      iFrame "Hh". iExists (Returned s), after. iFrame.
      iPureIntro. rewrite /copy (proj1 Hs). exists (Returned tt), after.
      split; first done. simpl. by destruct Hs.
  Qed.
End Copy.
