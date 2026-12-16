From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeJoinSource UnicodeJoinText
  UnicodeSliceRoute UnicodeSliceSpan UnicodeSliceSource.

Local Open Scope Z_scope.

Definition ul_aligned d c := has_layout_loc d (it_layout (unit_type (class_width c))).

Lemma ul_aligned_start p x i :
  ul_aligned (ui_payload p x) (ui_class x) -> ul_aligned (ul_start p x i) (ui_class x).
Proof.
  intros Ha. rewrite /ul_aligned /ul_start /class_kind -unit_offset.
  apply has_layout_loc_offset_loc; last exact Ha.
  by destruct (class_width (ui_class x)); exists 1.
Qed.

Lemma ul_sized_span c s i j :
  ul_sized c s -> ul_sized c (ul_slice s i j).
Proof.
  rewrite /ul_sized /ul_slice /character_count length_take length_drop.
  have [_ [[Hk _] _]] := class_footprint c. nia.
Qed.

Section Loan.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ Ψ : val -> iProp Σ).

  Lemma ul_consume_mono e c d s Φ Ψ :
    ul_consume e c d s Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ ul_consume e c d s Ψ.
  Proof.
    iIntros "Hcall Hnext". rewrite /ul_consume. destruct (class_ascii c).
    - iIntros (v Hv). iApply (wp_wand with "(Hcall [])"); first done. done.
    - iIntros (k v Hk Hv). iApply (wp_wand with "(Hcall [] [])"); [done|done|done].
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Implicit Types (inner : W -> option E -> iProp Σ).

  (* The constructor sees only the encoded segment. In particular
     it cannot assume that it ends at the source terminator. *)
  Definition ul_builder inner e c :=
    (□ ∀ d q s w, ⌜uj_fits c s⌝ -∗ ⌜ul_sized c s⌝ -∗ ⌜ul_aligned d c⌝ -∗
      d ↦{q} uj_units c s -∗ inner w None -∗
      ul_consume e c d s (λ v, d ↦{q} uj_units c s ∗
        object_post inner owned (build model s w) v))%I.

  Definition ul_close inner p x input :=
    (∀ w err, uj_source p input -∗ inner w err -∗ receiver p x ∗ runtime w err)%I.

  (* Parametrize the implementation resources accompanying each
     row. A binding can supply the constructor WP directly, or derive
     it from code, reader loans and allocation resources. *)
  Definition ul_rows_by e links
      (supply : (W -> option E -> iProp Σ) -> storage_class -> iProp Σ) :=
    (□ ∀ p x s w, ⌜string_view model w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      ∃ input inner, ⌜uj_text input s ∧ ul_sized (ui_class input) s ∧
        ul_aligned (ui_payload p input) (ui_class input)⌝ ∗
        ul_entries e links input ∗ uj_source p input ∗ inner w None ∗
        ul_close inner p x input ∗ supply inner (ui_class input))%I.

  Definition ul_rows e links :=
    ul_rows_by e links (λ inner c, ul_builder inner e c).

  Lemma ul_rows_from e links supply :
    (□ ∀ inner c, supply inner c -∗ ul_builder inner e c) -∗
    ul_rows_by e links supply -∗ ul_rows e links.
  Proof.
    iIntros "#Hbuild #Hrows !>" (p x s w Hview) "Hrecv Hw".
    iDestruct ("Hrows" with "[] Hrecv Hw") as (input inner)
      "(Hshape & Hentries & Hsrc & Hw & Hclose & Hsupply)"; first done.
    iExists input, inner. iFrame. by iApply "Hbuild".
  Qed.

  Lemma ul_return inner p x input action v :
    ul_close inner p x input -∗ uj_source p input -∗ object_post inner owned action v -∗
    receiver p x ∗ object_post runtime owned action v.
  Proof.
    iIntros "Hclose Hrow (%out & %after & %Hstep & Hpost)".
    destruct out as [y|err]; iDestruct "Hpost" as "[Hobj Hw]";
      iDestruct ("Hclose" with "Hrow Hw") as "[$ Hw]".
    - iExists (Returned y), after. by iFrame.
    - iExists (Raised err), after. by iFrame.
  Qed.
End Loan.
