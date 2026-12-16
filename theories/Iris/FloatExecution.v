From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects
  FloatMethods NumberFloat FloatSceneGraph FloatGraph FloatDispatch FloatReentry.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods
  GraphEdit ObjectCall Publication Realization PublishedExecution FloatReentry.

From SnakeEyes.Iris Require Export GraphExecution.

Section Runs.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (edit_state γ heap η).

  Lemma execute_boxed x w out after :
    effect_at (convert x) w out after ->
    hold x -∗ current w None ==∗ hold x ∗ success_refs hold out ∗ current after (pending out).
  Proof.
    iIntros (Hknown) "Hx Hw".
    iApply (execute_returning current hold (public_object γ η) x (convert x) x w out after
      (proj1 (public_real γ η)) Hknown).
    iDestruct (public_specs γ η) as "[#Hapi _]".
    by iApply ("Hapi" with "[Hx] Hw"); iFrame.
  Qed.

  Lemma execute_raw x w out after :
    effect_at (unbox x) w out after ->
    hold x -∗ current w None ==∗ hold x ∗ current after (pending out).
  Proof.
    iIntros (Hknown) "Hx Hw". iDestruct (public_specs γ η) as "[_ Hd]".
    by iApply (execute_scalar current hold (public_scalar γ η) unbox x w out after
      (proj2 (public_real γ η)) Hknown with "Hd Hx Hw").
  Qed.

  Theorem run_boxed m :
    hold source -∗ current (start m) None ==∗ hold source ∗
      success_refs hold (boxed_answer m) ∗ current (boxed_end m) (pending (boxed_answer m)).
  Proof. iApply (execute_boxed _ _ _ _ (proj1 (source_result m))). Qed.

  Theorem run_raw m :
    hold source -∗ current (start m) None ==∗ hold source ∗
      current (raw_end m) (pending (raw_answer m)).
  Proof. iApply (execute_raw _ _ _ _ (proj2 (source_result m))). Qed.

  (* Keep the first result while the source is converted again. Read
     both results as scalars, then rebox the exact second object and
     retain another independent root to that same identity. *)
  Theorem repeated_reads :
    hold source -∗ current (start Reenter) None ==∗
    hold source ∗ hold (box_id MinusOne) ∗ hold (box_id Seven) ∗
      hold (box_id Seven) ∗ current second_end None.
  Proof.
    iIntros "Hx Hw". destruct repeated_call as (_ & _ & Hfirst & Hsecond).
    iMod (execute_boxed _ _ _ _ Hfirst with "Hx Hw") as "(Hx & Hfirst & Hw)".
    iMod (execute_boxed _ _ _ _ Hsecond with "Hx Hw") as "(Hx & Hseven & Hw)".
    iMod (execute_raw _ _ _ _ (double_priority (profile reenter) (box_id MinusOne)
      second_end MinusOne eq_refl) with "Hfirst Hw") as "[Hfirst Hw]".
    iMod (execute_raw _ _ _ _ (double_priority (profile reenter) (box_id Seven)
      second_end Seven eq_refl) with "Hseven Hw") as "[Hseven Hw]".
    iMod (execute_boxed _ _ _ _ (exact_identity (profile reenter) no_number
      (box_id Seven) second_end eq_refl) with "Hseven Hw") as "(Hseven & Hother & Hw)".
    by iFrame.
  Qed.
End Runs.

Section Bootstrap.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation current γ η := (edit_state γ heap η).

  Lemma bootstrap x w : live (heap w) x ->
    ⊢ |==> ∃ γ η, root γ x ∗ current γ η w None.
  Proof. exact (bootstrap_edit heap w x (snapshot_closed w)). Qed.

  Theorem all_boxed m :
    ⊢ |==> ∃ γ η, root γ source ∗ success_refs (root γ) (boxed_answer m) ∗
      current γ η (boxed_end m) (pending (boxed_answer m)).
  Proof.
    iMod (bootstrap source (start m)) as (γ η) "[Hx Hw]".
    { apply constants_live. by left. }
    iMod (run_boxed γ η m with "Hx Hw") as "H". by iExists γ,η.
  Qed.
  Theorem all_raw m :
    ⊢ |==> ∃ γ η, root γ source ∗ current γ η (raw_end m) (pending (raw_answer m)).
  Proof.
    iMod (bootstrap source (start m)) as (γ η) "[Hx Hw]".
    { apply constants_live. by left. }
    iMod (run_raw γ η m with "Hx Hw") as "H". by iExists γ,η.
  Qed.

  Theorem overflow_after_release w :
    ⊢ |==> ∃ γ η, root γ huge ∗ current γ η (huge_end w) (Some overflow).
  Proof.
    iMod (bootstrap huge w) as (γ η) "[Hx Hw]".
    { apply constants_live, list_elem_of_In. vm_compute. tauto. }
    iMod (execute_raw γ η _ _ _ _ (proj1 (huge_result w)) with "Hx Hw") as "H".
    by iExists γ,η.
  Qed.

  Theorem successful_minus_one w :
    ⊢ |==> ∃ γ η, root γ small ∗ root γ (box_id MinusOne) ∗
      current γ η (emit (small_end w) (Box MinusOne)) None.
  Proof.
    iMod (bootstrap small w) as (γ η) "[Hx Hw]".
    { apply constants_live, list_elem_of_In. vm_compute. tauto. }
    iMod (execute_boxed γ η _ _ _ _ (proj2 (small_result w)) with "Hx Hw") as "H".
    by iExists γ,η.
  Qed.

  Theorem repeated_roots :
    ⊢ |==> ∃ γ η, root γ source ∗ root γ (box_id MinusOne) ∗
      root γ (box_id Seven) ∗ root γ (box_id Seven) ∗
      ⌜lookup_float second_end source = Some replacement⌝ ∗ current γ η second_end None.
  Proof.
    iMod (bootstrap source (start Reenter)) as (γ η) "[Hx Hw]".
    { apply constants_live. by left. }
    iMod (repeated_reads γ η with "Hx Hw") as "(Hs & Ha & Hb & Hc & Hw)".
    iModIntro. iExists γ,η. iFrame. iPureIntro.
    exact (proj1 (proj2 (effective_method second_end))).
  Qed.
End Bootstrap.
