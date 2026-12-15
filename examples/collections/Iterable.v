From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Collections IterableSet
  IterableScenario IterableChecks.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch Reference Size Collections
  TemporaryInt TemporarySize TemporaryKey.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Ordinary.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : iterable_model W O E.
  Variable base : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation factory := (iterable_factory m base).

  Lemma wp_ordinary_set (frozen : bool) client make p src w :
    eligible m base frozen src w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    set_new_spec factory runtime receiver owned frozen make -∗
    live_argument receiver p (Some src) -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p (Some src) ∗
      object_post runtime owned (build m base frozen src w) v }}.
  Proof.
    iIntros (Hbranch) "Hfn Hmake Hp Hw".
    iPoseProof (wp_set_new_client factory runtime receiver owned frozen client make p
      (Some src) w with "Hfn Hmake Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hcall) "H". iExists out,after. iFrame.
    iPureIntro. by apply (ordinary_call _ _ _ _ _ _ _ Hbranch).
  Qed.
End Ordinary.

Section Scripted.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Variable mode : phase.
  Variable frozen : bool.
  Local Notation input p := (live_argument receiver p (Some Source)).
  Local Notation answer w := (expected mode frozen w).

  (* The script describes a single input profile. No claims about
     unrelated objects or a null source are required. *)
  Definition source_call make : iProp Σ :=
    (□ ∀ p w, input p -∗ runtime w None -∗
      WP call_ptr make p {{ v, input p ∗ object_post runtime owned
        (set_call (model mode) frozen (Some Source) w) v }})%I.

  Lemma restrict_source make :
    set_new_spec (model mode) runtime receiver owned frozen make -∗ source_call make.
  Proof. iIntros "#Hmake !>" (p w) "Hp Hw". by iApply ("Hmake" with "Hp Hw"). Qed.

  Lemma wp_iterable_source client make p w :
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    source_call make -∗ input p -∗ runtime w None -∗
    WP call_ptr client p {{ v, input p ∗
      new_ref_result runtime owned (answer w).1 (answer w).2 v }}.
  Proof.
    iIntros "Hfn #Hmake Hp Hw".
    have Hcode : (if frozen then impl_client_frozen_new else impl_client_set_new) make =
        impl_client_set_new make by destruct frozen.
    iEval (rewrite Hcode) in "Hfn".
    iApply (wp_forward_ptr with "Hfn"). iApply (wp_wand with "(Hmake Hp Hw)").
    iIntros (v) "[$ H]". iDestruct "H" as (out after Hcall) "H".
    by apply (scenario mode frozen w) in Hcall as [-> ->].
  Qed.

  (* An exception is already pending, with all constructor temporaries
     released. The caller skips both its second call and its decref. *)
  Lemma wp_failed_steps it use drop make p w e Φ :
    (answer w).1 = Raised e ->
    source_call make -∗ input p -∗ runtime w None -∗
    (input p -∗ runtime (answer w).2 (Some e) -∗ Φ (i2v (-1) it)) -∗
    WP call_ptr make p {{ integer_steps it use drop Φ }}.
  Proof.
    iIntros (He) "#Hmake Hp Hw Hk". iApply (wp_wand with "(Hmake Hp Hw)").
    iIntros (z) "[Hp H]". iDestruct "H" as (out after Hcall) "H".
    apply (scenario mode frozen w) in Hcall as [Hout ->]. rewrite He in Hout. subst out.
    iDestruct "H" as "[%Hnull Hw]". iExists NULL_loc. iSplit; first done.
    iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
    by iApply ("Hk" with "Hp Hw").
  Qed.

  Lemma wp_failed_measure client make read drop p w e :
    (answer w).1 = Raised e ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    source_call make -∗ input p -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      input p ∗ runtime (answer w).2 (Some e) }}.
  Proof.
    iIntros (He) "Hfn Hmake Hp Hw".
    have Hcode : set_size_client frozen make read drop = measure_temporary make read drop
      by destruct frozen.
    iEval (rewrite Hcode) in "Hfn". iApply (wp_measure_temporary with "Hfn").
    iApply (wp_failed_steps _ _ _ _ _ _ _ _ He with "Hmake Hp Hw").
    iIntros "Hp Hw". by iFrame.
  Qed.

  Lemma wp_failed_lookup client make check drop p q w e :
    (answer w).1 = Raised e ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    source_call make -∗ input p -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      input p ∗ runtime (answer w).2 (Some e) }}.
  Proof.
    iIntros (He) "Hfn Hmake Hp Hw".
    have Hcode : set_contains_client frozen make check drop = test_temporary_key make check drop
      by destruct frozen.
    iEval (rewrite Hcode) in "Hfn". iApply (wp_temporary_key with "Hfn").
    iApply (wp_failed_steps _ _ _ _ _ _ _ _ He with "Hmake Hp Hw").
    iIntros "Hp Hw". by iFrame.
  Qed.
End Scripted.
