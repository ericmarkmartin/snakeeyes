From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BufferLayout BufferExports
  BufferAccess ParseUnits ParseStrings.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits.
Local Open Scope Z_scope.

Section Borrow.
  Context {Σ : gFunctors} {W O B K T E H P N : Type}.
  Variable m : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable integer : N -> Z -> Prop.
  Variable space cleared : P -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation access := (exports m).

  Variable has_release : binding Σ H bool.
  Variable reject : binding Σ H E.
  Variable get : binding Σ (H * P * N) (api_result (issued T O B) E).
  Variable drop : binding Σ P unit.
  Variable zero : N.

  Definition source_check :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗
       run has_release h (λ b, ⌜b = present (release_slot access w x)⌝ ∗
         receiver h x ∗ runtime w None))%I.

  Definition reject_spec :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗ run reject h (λ e,
      ∃ after, ⌜report m NeedSimpleBuffer x w e after⌝ ∗ receiver h x ∗
        runtime after (Some e)))%I.

  (* The parser needs only the storage identifier and length. Releasing
     the temporary view consumes its ticket and exporter root even if
     the slot redirected the request to a different provider. *)
  Definition borrow_entry : binding Σ (H * P) (api_result (B * Z) E).
  Proof.
    refine {| run := λ a Φ, run has_release a.1 (λ b,
      if b then run reject a.1 (λ e, Φ (Raised e))
      else run get (a.1,a.2,zero) (λ r,
        match r with
        | Returned i => run drop a.2 (λ _, Φ (Returned (projection i)))
        | Raised e => Φ (Raised e)
        end)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([]) "H"; iApply (run_wand with "H").
    - iIntros (e) "H". by iApply "Hk".
    - iIntros ([i|e]) "H"; last by iApply "Hk".
      iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition with_scratch (a : H * P) x := (receiver a.1 x ∗ space a.2)%I.

  Theorem implement_borrow :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    source_check -∗ reject_spec -∗
    acquire_spec access runtime receiver integer space fields ticket get -∗
    release_spec access runtime cleared fields ticket drop -∗
    unary_spec runtime with_scratch (borrow m) borrow_entry.
  Proof.
    iIntros (Hz Hspace) "#Htest #Hreject #Hget #Hdrop !>".
    iIntros ([h p] x w) "[Hh Hp] Hw".
    iApply (run_wand with "(Htest Hh Hw)"). iIntros (b) "(-> & Hh & Hw)".
    destruct (release_slot access w x) as [k|] eqn:Hrelease.
    - iApply (run_wand with "(Hreject Hh Hw)"). iIntros (e) "H".
      iDestruct "H" as (after Hreject) "[Hh Hw]". iExists after. iFrame.
      iPureIntro. by rewrite borrow_failure Hrelease.
    - iPoseProof ("Hget" $! h p zero x 0 w with "[//] Hh Hp Hw") as "H".
      iApply (run_wand with "H"). iIntros ([i|e]) "[Hh H]".
      + iDestruct "H" as (mid Hget) "[Hw Hview]".
        iApply (run_wand with "(Hdrop Hview Hw)"). iIntros (_) "[Hp H]".
        iDestruct "H" as (after Hdrop) "Hw".
        iDestruct (Hspace with "Hp") as "Hp". iExists after. iFrame.
        iPureIntro. apply borrow_success. split; first done. by exists i, mid.
      + iDestruct "H" as (after Hget) "[Hw Hp]". iExists after. iFrame.
        iPureIntro. by rewrite borrow_failure Hrelease.
  Qed.
End Borrow.

Section Slots.
  Context {Σ : gFunctors} {W O B K T E H F D : Type}.
  Variable m : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable slot : format -> D -> cell_state (write B) -> iProp Σ.

  Definition admitted count w t n us ds bytes :=
    profile (borrowed_strings m) count n us (ds : list D) bytes /\ safe_inputs m t n us w.

  Definition strings_spec count :=
    tuple_spec_for (borrowed_strings m) runtime receiver slot name (admitted count).

  Lemma narrow_domain count api :
    tuple_spec (borrowed_strings m) runtime receiver slot name count api -∗ strings_spec count api.
  Proof.
    apply (restrict_tuple (borrowed_strings m) runtime receiver slot name count (admitted count) api).
    by intros w t n us ds bytes [Hprofile _].
  Qed.
End Slots.
