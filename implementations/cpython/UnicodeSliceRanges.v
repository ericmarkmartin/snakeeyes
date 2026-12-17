From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UnicodeJoinSource UnicodeJoinText UnicodeSliceBounds
  UnicodeSliceRoute UnicodeSliceSpan UnicodeSliceSource UnicodeSliceLoan.

Local Open Scope Z_scope.

(* These are precisely the paths that reach a slice constructor.
   The interval can be empty even though the start is in range. *)
Definition ul_selected s i j :=
  0 ≤ i < character_count s ∧ i ≤ Z.min j (character_count s) ∧
    ul_whole i (Z.min j (character_count s)) (character_count s) = false.

Section Ranges.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Implicit Types (inner : W -> option E -> iProp Σ).

  Definition ul_handler e inner p input s i j w :=
    let c := ui_class input in let d := ul_start p input i in
    let bytes := uj_units c (ul_slice s i j) in
    (d ↦{ui_share input} bytes -∗ inner w None -∗
      ul_consume e c d (ul_slice s i j) (λ v, d ↦{ui_share input} bytes ∗
        object_post inner owned (build model (ul_slice s i j) w) v))%I.

  Definition ul_ranges_by e links
      (supply : (W -> option E -> iProp Σ) -> loc -> uj_input -> text -> Z -> Z -> W -> iProp Σ) :=
    (□ ∀ p x s i j w, ⌜string_view model w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      ∃ input inner, ⌜uj_text input s ∧ ul_sized (ui_class input) s ∧
        ul_aligned (ui_payload p input) (ui_class input)⌝ ∗
        ul_entries e links input ∗ uj_source p input ∗ inner w None ∗
        ul_close runtime receiver inner p x input ∗
        (⌜ul_selected s i j⌝ -∗ supply inner p input s i j w))%I.

  Definition ul_ranges e links := ul_ranges_by e links (ul_handler e).

  (* The enclosing allocation covers the complete source, even
     when the constructor only borrows a strict subspan. *)
  Lemma ul_ranges_from e links supply :
    (□ ∀ inner p input s i j w,
      ⌜uj_text input s ∧ ul_sized (ui_class input) s ∧
        ul_aligned (ui_payload p input) (ui_class input)⌝ -∗ ⌜ul_selected s i j⌝ -∗
      loc_in_bounds (ui_payload p input) (length (ui_bytes input)) -∗
      supply inner p input s i j w -∗ ul_handler e inner p input s i j w) -∗
    ul_ranges_by e links supply -∗ ul_ranges e links.
  Proof.
    iIntros "#Hbuild #Hrows !>" (p x s i j w Hview) "Hp Hw".
    iDestruct ("Hrows" $! p x s i j w with "[] Hp Hw") as (input inner Hshape)
      "(Hentries & Hsrc & Hw & Hclose & Hsupply)"; first done.
    iAssert (loc_in_bounds (ui_payload p input) (length (ui_bytes input))) as "#Hb".
    { iDestruct "Hsrc" as "(_ & _ & _ & _ & Hraw)". by iApply heap_mapsto_loc_in_bounds. }
    iExists input, inner. iFrame. iSplit; first done. iIntros (Hselected).
    by iApply ("Hbuild" with "[] [] Hb (Hsupply [])").
  Qed.

  (* Standalone constructor specifications remain sufficient. *)
  Lemma ul_ranges_of_rows e links :
    ul_rows model runtime receiver owned e links -∗ ul_ranges e links.
  Proof.
    iIntros "#Hrows !>" (p x s i j w Hview) "Hp Hw".
    iDestruct ("Hrows" $! p x s w with "[] Hp Hw") as (input inner Hshape)
      "(Hentries & Hsrc & Hw & Hclose & #Hbuilder)"; first done.
    iExists input, inner. iFrame. iSplit; first done.
    destruct Hshape as [[_ [Hfits _]] [Hsize Ha]].
    iIntros ([Hi _]) "Hspan Hw". iApply ("Hbuilder" with "[] [] [] Hspan Hw").
    - by iPureIntro; apply ul_fits.
    - by iPureIntro; apply ul_sized_span.
    - by iPureIntro; apply ul_aligned_start.
  Qed.
End Ranges.
