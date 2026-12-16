From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CPython Require Import SequenceCheck UnicodeAllocator UnicodeNewStorage
  CreatedText FromWideScanFrame FromWideEntry FromWideStorage FromWideNew FromWideRequests.

Local Open Scope Z_scope.

Section Publication.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation tm := (strings model).

  (* A representation lends the type row, a tracer-disabled success
     path and the no-memory reporter. Publishing a new reference is an
     entailment from the completed physical row and allocation ticket. *)
  Definition fw_publication new h :=
    (□ ∀ s w, ⌜fw_regular s ∧ valid_text s⌝ -∗ runtime w None -∗
      ∃ refs flags R S, ⌜feature flags (1 ≪ 28) = true⌝ ∗
        new_state new refs flags ∗ new_paths new h R S ∗
        ((R ∗ new_state new refs flags -∗ unavailable_text tm runtime s w) ∧
          (∀ p, fw_live_row token new refs flags S s p -∗ created_text tm runtime owned s w p)))%I.

  Lemma fw_new_allocator e new h N rt tbl :
    new_services token new h (fw_new e) N rt tbl -∗ fw_publication new h -∗
    fw_allocator model runtime owned e.
  Proof.
    iIntros "#Hservices #Hpublish !>" (s w [Hreg Hvalid]) "Hw".
    iDestruct ("Hpublish" $! s w with "[] Hw") as
      (refs flags R S Hflags) "(Hstate & Hpaths & Hrestore)"; first done.
    iPoseProof (fw_new_supply _ _ _ _ _ _ _ _ _ _ _ _ Hreg Hvalid Hflags
      with "Hservices Hstate Hpaths") as "Hnew".
    iIntros (v u Hv Hu). iApply (wp_wand with "(Hnew [//] [//])").
    iIntros (x) "[[Hv HR]|Hok]".
    - iDestruct "Hrestore" as "[Hfail _]". iLeft. iFrame "Hv". by iApply "Hfail".
    - iDestruct "Hrestore" as "[_ Hsuccess]". iRight.
      iDestruct "Hok" as (p Hp) "(Htest & Hspace & Hclose)".
      iExists p. iFrame "Htest Hspace". iSplit; first done. iIntros "Hpayload".
      by iApply ("Hsuccess" with "(Hclose Hpayload)").
  Qed.
End Publication.
