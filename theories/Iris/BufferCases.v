From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Tracing BufferExports
  BufferScene BufferCallbacks BufferCases BufferRoute.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ObjectCall Publication
  Realization RootedOperation PublishedExecution Tracing TracingUpdates GraphBootstrap
  GraphEdit BufferExports GraphExport NumberLong BufferCallbacks.

Section Runs.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ η κ heap table).
  Local Notation handle := (logical_handle hold).
  Local Notation owned := (owned_binding (E:=nat) (@eq (option nat)) handle).

  Definition published := publish_binding (entry γ η κ) publish_logical.
  Definition source_handle p x := (⌜x = source⌝ ∗ handle p x)%I.

  Lemma export_api : ⊢ unary_spec current handle conversion (owned published).
  Proof.
    iApply (publish_rooted current hold (@eq (option nat)) handle publish_logical
      conversion (entry γ η κ)).
    - iApply logical_publication.
    - iApply entry_correct.
  Qed.

  Theorem long_api :
    ⊢ long_spec profile other current source_handle (owned published).
  Proof.
    iIntros "!>" (h x w) "[-> Hx] Hw". iPoseProof export_api as "#Hapi".
    iApply (run_wand with "(Hapi Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[Hx Hw]". iExists after. iFrame. iSplit; last done.
    iPureIntro. by rewrite -selects_buffer in Hrun.
  Qed.

  Theorem run_source k :
    hold source -∗ current (start k) None ==∗
    hold source ∗ success_refs hold (answer k) ∗ current (final k) (pending (answer k)).
  Proof.
    iIntros "Hx Hw".
    iApply (execute_returning current hold published source (conversion source) source (start k)
      (answer k) (final k) (realize_logical _ (realize_entry γ η κ)) (conversion_at k)).
    iPoseProof export_api as "#Hapi". by iApply ("Hapi" with "[Hx] Hw"); iFrame.
  Qed.

  Lemma no_ticket k v :
    current (final k) (pending (answer k)) -∗ export_ticket γ κ tt v -∗ False.
  Proof.
    iIntros "[_ Htable] Ht". iDestruct (ticket_registered with "Htable Ht") as %Hrow.
    by rewrite final_closed lookup_empty in Hrow.
  Qed.
End Runs.

Section Bootstrap.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Local Notation current γ η κ := (registered γ η κ heap table).

  Lemma bootstrap k :
    ⊢ |==> ∃ γ η κ, root γ source ∗ current γ η κ (start k) None.
  Proof.
    iMod (bootstrap_graph (heap (start k)) ∅ (scene_closed _)) as (γ) "(Hs & _ & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (traced_root γ _ _ source with "Hs") as "[Hs Hx]".
    { apply constant_live. by unfold constants; set_solver. }
    iMod (ghost_var_alloc (start k,(None : option nat))) as (η) "Hv".
    iMod (new_export_table (Ticket := unit) (Id := nat) (B := unit)) as (κ) "Ht".
    iModIntro. iExists γ,η,κ. iFrame "Hx Ht". iExists _. by iFrame.
  Qed.

  Theorem all_outcomes k :
    ⊢ |==> ∃ γ η κ, root γ source ∗ success_refs (root γ) (answer k) ∗
      current γ η κ (final k) (pending (answer k)).
  Proof.
    iMod (bootstrap k) as (γ η κ) "[Hx Hw]".
    iMod (run_source γ η κ k with "Hx Hw") as "H". by iExists γ,η,κ.
  Qed.

  Theorem after_partial :
    ⊢ |==> ∃ γ η κ, root γ source ∗
      ⌜lookup (final Partial) = Some new_release⌝ ∗
      edit_state γ heap η (final Partial) (Some value_error) ∗
      export_table (Ticket:=unit) (Id:=nat) (B:=unit) κ ∅.
  Proof.
    iMod (all_outcomes Partial) as (γ η κ) "(Hx & _ & Hw & Htable)".
    iModIntro. iExists γ,η,κ. rewrite final_closed. iFrame. done.
  Qed.
End Bootstrap.
