From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ContextEdge CacheProgram
  ContextActions ContextCases.
From SnakeEyes.Iris Require Import Contract Ownership Collection Tracing RootList
  CountedTransition RegisteredRoots RegisteredContext RegisteredAlias
  ExtendedCoverage RootRelease GetterSweep ContextHook.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Local Notation rs := (roots caller).
  Local Notation err := (Some next).
  Local Notation get γ η := (getter γ η site current).
  Local Notation put γ η := (ContextHook.set γ η site old).
  Local Notation state γ η := (storage γ η site current).

  (* A concrete setter and a read after the callback, with both the
     original caller and the raised indicator retaining the replacement. *)
  Definition calls γ η :=
    run (put γ η) (src,err) (λ _,run (get γ η) src
      (λ visible,⌜visible = None⌝ ∗ state γ η result rs err))%I.

  Lemma assignment γ η :
    root γ next -∗ state γ η entry (register rs err) err -∗ calls γ η.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (run_set γ η site old entry rs err err with "Hw Hx") as "H".
    iEval (rewrite call) in "H".
    iApply (run_wand (put γ η) with "H"). iIntros (_) "Hw".
    iPoseProof (run_getter γ η site current result rs err with "Hw") as "H".
    iApply (run_wand (get γ η) with "H"). by iIntros (v) "(-> & _ & $)".
  Qed.

  (* Like inspect_context_assignment, take two fresh occurrences of
     next, one for PyErr_SetRaisedException and one for SetContext. *)
  Theorem prepare :
    ⊢ |==> ∃ γ η,list_roots γ caller ∗ Iris.ContextEdge.remainder γ site ∗ calls γ η.
  Proof.
    iMod (initialized initial caller entry closed rooted_entry)
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite /caller !list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Hnext & Htail)".
    iMod (raise_copy γ initial η entry rs err with "Hnext Hw") as "[Hnext Hw]".
    iMod (copy γ initial η entry rs err err with "Hnext Hw") as "(Hnext & Hx & Hw)".
    iDestruct (Iris.ContextEdge.focus γ site (current entry) with "Hfacts") as "[Hd Hrest]".
    iModIntro. iExists γ,η. iFrame "Hrest".
    iSplitL "Hsrc Hnext Htail"; first by rewrite /caller !list_roots_cons; iFrame.
    iApply (assignment with "Hx [Hw Hd]"). by iSplitL "Hw".
  Qed.

  Theorem reentrant :
    ⊢ |==> ∃ γ η,list_roots γ caller ∗ retired γ old ∗
      observed γ η final rs err result.
  Proof.
    iMod prepare as (γ η) "(Hcaller & Hrest & H)".
    iMod (realize_set γ η site old (src,err) _ with "H") as (_) "H".
    iMod (realize_getter γ η site current src _ with "H") as (v) "(-> & [Hw Hd])".
    iMod (RootRelease.collect γ η final rs err result with "[Hd Hrest] Hw") as "H".
    { rewrite /final Iris.ContextEdge.focus. by iFrame. }
    iDestruct "H" as "(Hfacts & Hw & #Hdead)".
    iModIntro. iExists γ,η. iFrame "Hcaller". iSplitR.
    - by iApply (retired_member _ _ _ _ (proj1 released_old) with "Hdead").
    - by iFrame.
  Qed.

  Definition cycle := Frame (Some next) [].
  Local Notation holding γ η :=
    (GetterSweep.retained γ η loop_heap cycle outside None (Some next)).

  Theorem preserve_cycle :
    ⊢ |==> ∃ γ η,root γ singleton ∗ holding γ η.
  Proof.
    iMod (initialized loop_heap [src;singleton] cycle loop_closed loop_inputs)
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite !list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Hglobal & _)".
    have Hrs : occurrences [src;singleton] = borrowed.
    { by rewrite /occurrences /borrowed /outside /roots list_to_set_disj_cons
        /register comm_L. }
    iEval (rewrite Hrs) in "Hw".
    iDestruct (Iris.ContextEdge.focus γ loop (current cycle) with "Hfacts") as "[Hd Hrest]".
    iMod (read_and_release γ η loop current cycle outside None with "Hsrc Hrest [Hw Hd]") as "H"; first by iSplitL "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem collect_cycle :
    ⊢ |==> ∃ γ η,root γ singleton ∗ retired γ src ∗ retired γ next ∗
      retired γ traceback_id ∗ retired γ locals_id ∗
      observed γ η loop_heap outside None cycle.
  Proof.
    iMod preserve_cycle as (γ η) "[Hglobal H]".
    iMod (GetterSweep.release with "H") as "[Hw #Hdead]".
    destruct loop_lost as (Hs & Hn & Ht & Hl).
    iModIntro. iExists γ,η. iFrame "Hglobal Hw".
    iSplit; first by iApply (retired_member _ _ _ _ Hs with "Hdead").
    iSplit; first by iApply (retired_member _ _ _ _ Hn with "Hdead").
    iSplit; first by iApply (retired_member _ _ _ _ Ht with "Hdead").
    by iApply (retired_member _ _ _ _ Hl with "Hdead").
  Qed.
End Cases.
