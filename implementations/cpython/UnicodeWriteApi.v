From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed StringMutation.
From SnakeEyes.CAPI Require Import StringMutation.
From SnakeEyes.CPython Require Import IndexBounds UnicodeClass UnicodeCells UnicodeModifiable
  UnicodeWriteFrame UnicodeWriteGuard UnicodeWriteLimit UnicodeWrite UnicodeWriteModel.

Local Open Scope Z_scope.

Section Loans.
  Context `{!refinedcG Σ}.

  Lemma write_report_wand e why (P Q : iProp Σ) :
    write_report e why P -∗ (P -∗ Q) -∗ write_report e why Q.
  Proof.
    destruct why; iIntros "H HP"; try done;
      iApply (wp_wand with "H"); iIntros (_) "H"; by iApply "HP".
  Qed.

  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable handle : loc -> O -> cells -> iProp Σ.

  Definition write_commit p x old w c (P : iProp Σ) :=
    (∀ i ch, ⌜i ∈ i64⌝ -∗ ⌜ch ∈ u32⌝ -∗ ⌜write_error model w x old i ch = None⌝ -∗
      unicode_cells p c old ∗
      (P -∗ unicode_cells p c (replace_at old i (Some ch)) -∗
        ∃ after, ⌜write_effect model x i ch w after ∧
          storage_view model Characters after x (replace_at old i (Some ch))⌝ ∗
          handle p x (replace_at old i (Some ch)) ∗ runtime after None))%I.

  (* A row can be returned intact or committed with a changed array.
     Only the latter case requires the array's writable memory. *)
  Definition write_rows m :=
    (□ ∀ p x old w, ⌜storage_view model Characters w x old⌝ -∗ handle p x old -∗
      runtime w None -∗ ∃ s flags c (R : iProp Σ),
        let P := (write_header p s flags (Z.of_nat (length old)) ∗ R)%I in
        ⌜write_shape model w x m s flags c⌝ ∗ P ∗
        (if write_rejected flags (wi_byte s) then emp else write_type_checks m s flags R) ∗
        ((P -∗ handle p x old ∗ runtime w None) ∧ write_commit p x old w c P))%I.

  Definition write_reports e :=
    (□ ∀ p x old w i ch why, ⌜storage_view model Characters w x old⌝ -∗
      ⌜write_error model w x old i ch = Some why⌝ -∗ handle p x old -∗ runtime w None -∗
      write_report e why (∃ err after, ⌜fail model why w err after ∧
        storage_view model Characters after x old⌝ ∗ handle p x old ∗ runtime after (Some err)))%I.
End Loans.

Section Api.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.
  Let handle := storage_ref owned_ref building Characters.

  Theorem wp_write_char_api e m links api :
    write_entries e m links api CompactASCII -∗
    write_rows model runtime handle m -∗ write_reports model runtime handle e -∗
    write_api model runtime owned_ref building api.
  Proof.
    iIntros "#Hentries #Hrows #Hreports !>" (p iv cv x old i ch w Hi Hch Hview) "Hp Hw".
    iDestruct ("Hrows" $! p x old w with "[//] Hp Hw") as (s flags c R)
      "(%Hshape & [Hheader HR] & Hchecks & Hclose)".
    iApply (wp_PyUnicode_WriteChar e m links api p iv cv i ch s flags (Z.of_nat (length old))
      R c _ Hi Hch with "Hentries").
    iFrame "Hheader HR". iSplit; first by iPureIntro; lia.
    iSplitL "Hchecks".
    { destruct (write_rejected flags (wi_byte s)) eqn:Hreject; first done.
      destruct (in_range i (Z.of_nat (length old))); last done.
      iFrame. iPureIntro. by apply (proj2 Hshape). }
    rewrite (write_problem_exact _ _ _ _ _ _ _ _ _ _ Hshape).
    destruct (write_error model w x old i ch) as [why|] eqn:Herror.
    - iDestruct "Hclose" as "[Hclose _]". iIntros "Hfields".
      iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
      iApply (write_report_wand with "(Hreports [//] [//] Hp Hw)").
      iIntros "H". iDestruct "H" as (err after [Hfail Hafter]) "[Hp Hw]".
      iExists (Raised err). iSplit; first done. iExists old, after. iFrame.
      iPureIntro. rewrite /write Herror. split; first done. split; last done.
      by exists err.
    - iDestruct "Hclose" as "[_ Hcommit]".
      iDestruct ("Hcommit" $! i ch with "[] [] [//]") as "[Hcells Hclose]".
      { by iPureIntro; eapply val_to_Z_in_range. }
      { by iPureIntro; eapply val_to_Z_in_range. }
      iDestruct (unicode_cells_at _ _ _ _ (write_ok_index _ _ _ _ _ _ Herror) with "Hcells")
        as "[$ Hrestore]".
      iIntros "Hfields Hcell".
      iDestruct ("Hclose" with "Hfields (Hrestore Hcell)") as (after [Heffect Hafter]) "[Hp Hw]".
      iExists (Returned tt). iSplit; first done. iExists (replace_at old i (Some ch)), after.
      iFrame. iPureIntro. by rewrite /write Herror.
  Qed.
End Api.
