From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction Memory.
From SnakeEyes.CAPI Require Import Unary Construction Memory.
From SnakeEyes.CPython Require Import MemoryGC ListResizeFrame ListVacant ListNewFrame
  ListNewStart ListNewObject ListNewSpace ListNewFinish ListNewCalloc ListNew
  ListNewMemory ListNewServices.

Local Open Scope Z_scope.

Section New.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ptr : O -> loc.
  Variable shell : O -> list (option O) -> iProp Σ.
  Variable fresh tracked : W -> loc -> iProp Σ.
  Local Notation building := (list_building token ptr shell).
  Local Notation post := (create_post model runtime building ListPayload).

  Lemma list_error_post n w why v :
    val_to_loc v = Some NULL_loc ->
    ((n < 0 ∧ why = NegativeSize) ∨ (0 ≤ n ∧ why = AllocationFailed)) ->
    list_build_error model runtime why w -∗ post n w v.
  Proof.
    iIntros (Hv Hwhy) "Herr". iDestruct "Herr" as (err after Herr) "Hw".
    iExists NULL_loc, (Raised err), after. iFrame "Hw".
    iSplit; first done. iSplitR; first iApply wp_if_precond_null. iSplit; last done.
    iPureIntro. destruct Hwhy as [[Hn ->]|[Hn ->]].
    - by apply BadSize.
    - by apply NoSpace.
  Qed.

  Lemma list_commit_register e w p base n :
    0 ≤ n -> list_track fresh tracked e -∗ list_register model runtime ptr shell tracked -∗
    fresh w p -∗ builder_slots token ptr base (vacant n) -∗ list_commit e p base n (post n w).
  Proof.
    iIntros (Hn) "#Htrack #Hregister Hfresh Hslots Hheader".
    iDestruct "Hheader" as "((#Hb & Hn) & Hcap & Hitems)".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
    iPoseProof ("Htrack" with "Hfresh") as "Hcall".
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (v) "Htracked".
    iMod ("Hregister" $! w p n with "[] Htracked") as
      (x after [Hp Halloc]) "(Hshell & Hflags & Hw)"; first done.
    iModIntro. iExists p, (Returned x), after. iFrame "Hw".
    iSplit; first by iPureIntro; apply val_to_of_loc.
    iSplitR.
    { iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iSplit; first by iPureIntro; apply Created.
    iSplit; first by iPureIntro; change (1 ≤ p.2) in Hlo; lia.
    iSplit; first done. iFrame "Hshell Hflags".
    iExists base. iFrame "Hslots".
    rewrite /vacant repeat_length (Z2Nat.id n Hn). by iFrame "Hb Hn Hcap Hitems".
  Qed.

  Lemma list_initialize_register e w p n :
    0 ≤ n -> calloc_api (aligned_ticket token) MemDomain (ln_calloc e) -∗
    list_diagnostics model runtime e -∗ list_cancel runtime fresh e -∗
    list_track fresh tracked e -∗ list_register model runtime ptr shell tracked -∗
    blank_list p ∗ fresh w p -∗ list_initialize e n (post n w) p.
  Proof.
    iIntros (Hn) "#Hcalloc [_ #Hfail] #Hcancel #Htrack #Hregister [$ Hfresh]".
    destruct (decide (n = 0)) as [->|Hpos].
    - iApply (list_commit_register _ _ _ _ _ Hn with "Htrack Hregister Hfresh []").
      by iApply builder_slots_empty.
    - iApply (list_calloc_from_memory token ptr e p n _ ltac:(lia) with "Hcalloc").
      iSplit.
      + iIntros "Hn Hcap Hnull".
        iPoseProof ("Hcancel" with "Hfresh Hn Hcap Hnull") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "Hw".
        iApply (wp_wand with "(Hfail Hw)"). iIntros (r) "[%Hr Herr]".
        iApply (list_error_post n w _ _ Hr with "Herr"). by right.
      + iIntros (base) "Hslots".
        by iApply (list_commit_register _ _ _ _ _ Hn with "Htrack Hregister Hfresh Hslots").
  Qed.

  Theorem wp_PyList_New e api :
    list_new_entries e api -∗ calloc_api (aligned_ticket token) MemDomain (ln_calloc e) -∗
    list_diagnostics model runtime e -∗ list_reserve model runtime fresh e -∗
    list_cancel runtime fresh e -∗ list_track fresh tracked e -∗
    list_register model runtime ptr shell tracked -∗
    create_spec model runtime building ListPayload api.
  Proof.
    iIntros "#Hfn #Hcalloc #Hdiagnostics #Hreserve #Hcancel #Htrack #Hregister !>" (v n w Hv) "Hw".
    iApply (wp_PyList_New_at _ _ _ _ _ Hv with "Hfn").
    rewrite /list_create_inputs. destruct (decide (n < 0)) as [Hneg|Hn].
    - iDestruct "Hdiagnostics" as "[Hbad _]". iApply (wp_wand with "(Hbad Hw)").
      iIntros (u) "Herr". iApply (list_error_post n w _ _ (val_to_of_loc _) with "Herr"). by left.
    - iApply (list_source_mono with "(Hreserve Hw)"). iSplit.
      + iIntros "Herr". iApply (list_error_post n w _ _ (val_to_of_loc _) with "Herr").
        right. split; [lia|done].
      + iIntros (p) "Hfresh".
        by iApply (list_initialize_register e w p n ltac:(lia)
          with "Hcalloc Hdiagnostics Hcancel Htrack Hregister Hfresh").
  Qed.
End New.
