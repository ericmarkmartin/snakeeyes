From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import Ternary Reference.
From SnakeEyes.CPython Require Import TruthCode CheckCall RecursiveCall MakeTpCallFrame
  MakeTpCall MakeTpCallNoArgs VectorFields BoundCallFrame BoundCall BoundGuard BoundSlot.

Section Recursion.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable enter : iProp Σ.
  Variable mt : mt_symbols.
  Variable t : loc.

  (* The receiver, tuple and optional keywords remain borrowed from the
     caller. Its initial world can also supply the slot lookup. The
     callee runs under the nested interpretation if the guard allows it. *)
  Definition bc_reply (Φ : val -> iProp Σ) r :=
    (∃ out after, new_ref_result nested owned out after r ∗
      (new_ref_result runtime owned out after r -∗ Φ r))%I.

  Definition bc_service p a k target w (Φ : val -> iProp Σ) :=
    ((∀ err after, ⌜check w (Raised err) after⌝ -∗
      runtime after (Some err) -∗ Φ (val_of_loc NULL_loc)) ∧
     (∀ mid, ⌜check w (Returned tt) mid⌝ -∗ nested mid None -∗
       WP call_three (fn_loc target) p (val_of_loc a) k {{ bc_reply Φ }}))%I.

  Lemma bc_checked p a k fn w Φ :
    mt_checks check runtime nested owned enter mt t -∗
    runtime w None -∗ bc_service p a k fn w Φ -∗ bc_guard mt t p a k fn Φ.
  Proof.
    iIntros "(#Henter & #Hleave & #Hcheck) Hw Hservice".
    iDestruct ("Henter" with "Hw") as (q) "[Hmsg Hcall]".
    iApply (wp_wand with "(Hcall Hmsg)"). iIntros (v) "(%n & %Hv & Hdepth)".
    iExists n. iSplit; first done. destruct (bool_decide (n ≠ 0%Z)).
    - iDestruct "Hdepth" as (err after Herr) "Hw".
      iDestruct "Hservice" as "[Hreject _]". by iApply ("Hreject" with "[] Hw").
    - iDestruct "Hdepth" as (mid Hmid) "[Htoken Hw]".
      iDestruct "Hservice" as "[_ Hinvoke]".
      iApply (wp_wand with "(Hinvoke [] Hw)"); first done.
      iIntros (r) "(%out & %after & Hnew & Hnext)".
      iDestruct (mt_restore_result runtime nested owned with "Hnew") as "($ & Hw & Hrestore)".
      iApply (wp_wand with "(Hleave Htoken Hw)"). iIntros (ignored) "Hw".
      iApply (wp_wand with "(Hcheck (Hrestore Hw))"). iIntros (result) "[-> Hnew]".
      by iApply "Hnext".
  Qed.

  Theorem wp_checked_slot dict vector env api p a k info typ fn w Φ :
    bc_entries mt dict vector env api -∗ fntbl_entry (mt_type mt) impl_Py_TYPE -∗
    mt_checks check runtime nested owned enter mt t -∗
    vector_fields p None info -∗
    (vector_fields p None info -∗ mt_slot p typ (Some fn) ∗
      (mt_slot p typ (Some fn) -∗ runtime w None ∗ bc_service p a k fn w Φ)) -∗
    WP bc_call api t p a k {{ Φ }}.
  Proof.
    iIntros "Hentries Htype Hchecks Hfields Hslot".
    iApply (wp_bound_fallback with "Hentries Htype Hfields").
    iIntros "Hfields". iDestruct ("Hslot" with "Hfields") as "[Hslot Hclose]".
    iExists typ, (Some fn). iFrame "Hslot". iIntros "Hslot".
    iDestruct ("Hclose" with "Hslot") as "[Hw Hservice]".
    by iApply (bc_checked with "Hchecks Hw Hservice").
  Qed.
End Recursion.
