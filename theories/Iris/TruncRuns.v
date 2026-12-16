From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects GraphEdit
  Methods MethodIndex Integral IndexedInteger IndexedResult Conversion IntegralMethods
  TruncMethod NumberLong TruncGraph TruncCapture.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods
  GraphTransition GraphEdit GraphAnswer RootedOperation RootedTest StorageRead
  LengthConversion MethodIndex IndexedResult IntegralMethods Consumption
  Realization RealizeEffects.
From SnakeEyes.Iris Require Import MethodComparison MethodInvocation MethodProbe
  TruncMethod NumberLong TruncServices.
From SnakeEyes.Runtime Require Import Tracing.
From SnakeEyes.Iris Require Import TruncCapture Tracing TracingUpdates GraphBootstrap
  Publication ObjectCall PublishedExecution.

Section Runs.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation handle := (logical_handle hold).
  Local Notation owned := (owned_binding (E:=nat) (@eq (option nat)) handle).

  Definition published := publish_binding (entry γ η) publish_logical.

  Theorem published_long :
    ⊢ long_spec profile other current handle (owned published).
  Proof.
    iApply (publish_rooted current hold (@eq (option nat)) handle publish_logical
      convert (entry γ η)).
    - iApply logical_publication.
    - iApply entry_ok.
  Qed.

  Lemma execute x w out after :
    effect_at (convert x) w out after ->
    hold x -∗ current w None ==∗ hold x ∗ success_refs hold out ∗ current after (pending out).
  Proof.
    iIntros (Hknown) "Hx Hw".
    iApply (execute_returning current hold published x _ x w out after
      (realize_logical _ (realize_entry γ η)) Hknown).
    iPoseProof published_long as "#Hapi". by iApply ("Hapi" with "[Hx] Hw"); iFrame.
  Qed.

  Theorem run_first mode :
    hold receiver -∗ current (start mode) None ==∗
    hold receiver ∗ success_refs hold (first_result mode) ∗
    current (first_scene mode) (pending (first_result mode)).
  Proof. iApply (execute _ _ _ _ (first_call mode)). Qed.

  Theorem run_twice :
    hold receiver -∗ current (start Normal) None ==∗
    hold receiver ∗ hold ninety_one ∗ hold seventy_two ∗ current second_scene None.
  Proof.
    iIntros "Hx Hw". iMod (run_first Normal with "Hx Hw") as "(Hx & Hfirst & Hw)".
    iMod (execute _ _ _ _ second_call with "Hx Hw") as "(Hx & Hsecond & Hw)".
    by iFrame.
  Qed.

  (* Reconvert the first result after the class edits. The physical
     identity is abstract, but a third call still has to retain it. *)
  Theorem reuse_first :
    hold receiver -∗ current (start Normal) None ==∗
    hold receiver ∗ hold ninety_one ∗ hold ninety_one ∗ hold seventy_two ∗
    ∃ rs, ⌜2 ≤ multiplicity ninety_one rs⌝ ∗ tracing_state γ (heap second_scene) rs ∗
      ghost_var η 1 (second_scene, (None : option nat)).
  Proof.
    iIntros "Hx Hw". iMod (run_twice with "Hx Hw") as "(Hx & H1 & H2 & Hw)".
    have He := long_exact profile other ninety_one second_scene eq_refl.
    iMod (execute _ _ _ _ He with "H1 Hw") as "(H1 & H3 & Hw)".
    iDestruct "Hw" as (rs) "([Hs Hfacts] & Hghost & _)".
    iDestruct (aliases_count γ _ rs ninety_one with "Hs H1 H3") as %Hcount.
    iModIntro. by iFrame.
  Qed.
End Runs.

Section Closed.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation current γ η := (edit_state γ heap η).

  Lemma bootstrap m :
    ⊢ |==> ∃ γ η, root γ receiver ∗ current γ η (start m) None.
  Proof.
    iMod (bootstrap_graph (heap (start m)) ∅ (snapshot_closed _))
      as (γ) "(Hs & _ & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (traced_root γ _ _ receiver with "Hs") as "[Hs Hx]".
    { apply constants_live, list_elem_of_In. vm_compute. tauto. }
    iMod (ghost_var_alloc (start m,(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hx". iExists _. by iFrame.
  Qed.

  Theorem all_outcomes m :
    ⊢ |==> ∃ γ η, root γ receiver ∗ success_refs (root γ) (first_result m) ∗
      current γ η (first_scene m) (pending (first_result m)).
  Proof.
    iMod (bootstrap m) as (γ η) "[Hx Hw]".
    iMod (run_first γ η m with "Hx Hw") as "H". by iExists γ,η.
  Qed.

  Theorem capture_then_reread :
    ⊢ |==> ∃ γ η, root γ receiver ∗ root γ ninety_one ∗ root γ seventy_two ∗
      ⌜payload ninety_one = Some 91%Z ∧ payload seventy_two = Some 72%Z⌝ ∗
      ⌜lookup_trunc second_scene receiver = Some replacement ∧
        lookup_index second_scene provisional = Some index_function⌝ ∗
      current γ η second_scene None.
  Proof.
    iMod (bootstrap Normal) as (γ η) "[Hx Hw]".
    iMod (run_twice γ η with "Hx Hw") as "(Hx & Hfirst & Hsecond & Hw)".
    iModIntro. iExists γ,η. iFrame. iSplit; first done.
    iPureIntro. by rewrite selected_receiver provisional_index.
  Qed.
End Closed.
