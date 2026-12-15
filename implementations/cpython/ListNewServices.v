From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction Memory.
From SnakeEyes.CAPI Require Import Unary Construction.
From SnakeEyes.CPython Require Import FeatureSizes ListResizeFrame ListVacant
  ListNewFrame ListNewStart ListNewObject ListNewSpace.

Local Open Scope Z_scope.

Section Builder.
  Context `{!refinedcG Σ}.
  Context {O : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ptr : O -> loc.
  Variable shell : O -> list (option O) -> iProp Σ.

  (* Private storage has exact capacity. The shell carries the
     construction right and the caller's newly owned reference. *)
  Definition list_building kind p x slots : iProp Σ :=
    (⌜kind = ListPayload ∧ p = ptr x⌝ ∗ shell x slots ∗ has_feature p 25 ∗
      ∃ base, list_header p base (length slots) (length slots) ∗
        builder_slots token ptr base slots)%I.
End Builder.

Section Services.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ptr : O -> loc.
  Variable shell : O -> list (option O) -> iProp Σ.
  Variable fresh tracked : W -> loc -> iProp Σ.

  Definition list_build_error why w :=
    (∃ err after, ⌜build_error model why w err after⌝ ∗ runtime after (Some err))%I.

  Definition list_diagnostics e : iProp Σ :=
    ((□ ∀ w, runtime w None -∗
       WP new_bad_size e {{ _, list_build_error NegativeSize w }}) ∗
     (□ ∀ w, runtime w None -∗ WP Call (Val (ln_error e)) [] {{ v,
       ⌜val_to_loc v = Some NULL_loc⌝ ∗ list_build_error AllocationFailed w }}))%I.

  Definition list_reserve e :=
    (□ ∀ w, runtime w None -∗
      list_source e (list_build_error AllocationFailed w) (λ p, blank_list p ∗ fresh w p))%I.

  Definition list_cancel e :=
    (□ ∀ w p, fresh w p -∗ blank_size p -∗ blank_capacity p -∗ list_null_items p -∗
      WP call_ptr (ln_dec e) p {{ _, runtime w None }})%I.

  Definition list_track e :=
    (□ ∀ w p, fresh w p -∗ WP call_ptr (ln_track e) p {{ _, tracked w p }})%I.

  (* Commit the ghost update only on the successful allocation path.
     Capacity, ob_size, ob_item and array ownership come from the body. *)
  Definition list_register :=
    (□ ∀ w p n, ⌜0 ≤ n⌝ -∗ tracked w p ==∗
      ∃ x after, ⌜p = ptr x ∧ allocate model ListPayload n w x after⌝ ∗
        shell x (vacant n) ∗ has_feature p 25 ∗ runtime after None)%I.
End Services.

Section Source.
  Context `{!refinedcG Σ}.

  Lemma list_source_mono e R R' K K' :
    list_source e R K -∗ ((R -∗ R') ∧ (∀ p, K p -∗ K' p)) -∗ list_source e R' K'.
  Proof.
    iIntros "Hsrc Hnext". iDestruct "Hsrc" as (t interp k Hk) "(Htls & Hk & Hcase)".
    iExists t, interp, k. iFrame. iSplit; first done.
    iIntros "Htls". iSpecialize ("Hcase" with "Htls"). destruct (decide (0 < k)).
    - iDestruct "Hcase" as (p) "[Hp Hcase]". iExists p. iFrame "Hp".
      iIntros "Hk Hp". iSpecialize ("Hcase" with "Hk Hp"). iApply (wp_wand with "Hcase").
      iDestruct "Hnext" as "[_ Hnext]". iIntros (v) "HK". by iApply "Hnext".
    - iIntros "Hk". iSpecialize ("Hcase" with "Hk"). iApply (wp_wand with "Hcase").
      iIntros (v) "Hresult". iDestruct "Hresult" as (p Hv) "[Ht Hcase]".
      iExists p. iFrame. iSplit; first done. destruct (decide (p = NULL_loc)).
      + iDestruct "Hnext" as "[Hnext _]". by iApply "Hnext".
      + iDestruct "Hnext" as "[_ Hnext]". by iApply "Hnext".
  Qed.
End Source.
