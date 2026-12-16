From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Floating FloatText BufferExports
  BufferScene FloatScene FloatService FloatCases.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ObjectCall Publication
  Realization RootedOperation PublishedExecution GraphEdit BufferExports GraphExport
  FloatText FloatScene FloatService.
Require SnakeEyes.Iris.BufferCases SnakeEyes.Iris.Floating.

Section Runs.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ nat,
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ η κ heap table).
  Local Notation handle := (logical_handle hold).
  Local Notation owned := (owned_binding (E:=nat) (@eq (option nat)) handle).

  Definition published := publish_binding (entry γ η κ) publish_logical.

  Theorem float_api : ⊢ input_spec (model gname) current handle (owned published).
  Proof.
    iApply (publish_rooted current hold (@eq (option nat)) handle publish_logical
      (read_float (model gname)) (entry γ η κ)).
    - iApply logical_publication.
    - iApply entry_correct.
  Qed.

  Corollary abstract_api :
    ⊢ Iris.Floating.parse_spec floats current handle (owned published).
  Proof.
    iApply (project_input (model gname) current handle (owned published)
      (scratch_stable gname) (drop_stable gname) (values gname) (covered gname)).
    iApply float_api.
  Qed.

  Theorem run_source k :
    hold source -∗ current (start k) None ==∗
    hold source ∗ success_refs hold (outcome k) ∗ current (final k) (pending (outcome k)).
  Proof.
    iIntros "Hx Hw".
    iApply (execute_returning current hold published source (read_float (model gname) source)
      source (start k) (outcome k) (final k) (realize_logical _ (entry_realizable γ η κ))
      (conversion_at gname k)).
    iPoseProof float_api as "#Hapi". by iApply ("Hapi" with "[Hx] Hw"); iFrame.
  Qed.

  Lemma no_ticket k v :
    current (final k) (pending (outcome k)) -∗ export_ticket γ κ tt v -∗ False.
  Proof.
    iIntros "[_ Htable] Ht". iDestruct (ticket_registered with "Htable Ht") as %Hrow.
    by rewrite final_closed lookup_empty in Hrow.
  Qed.
End Runs.

Section Bootstrap.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ nat,
    !ghost_mapG Σ unit (export_view nat unit)}.
  Local Notation current γ η κ := (registered γ η κ heap table).

  Theorem all_outcomes k :
    ⊢ |==> ∃ γ η κ, root γ source ∗ success_refs (root γ) (outcome k) ∗
      current γ η κ (final k) (pending (outcome k)).
  Proof.
    iMod (BufferCases.bootstrap k) as (γ η κ) "[Hx Hw]".
    iMod (run_source γ η κ k with "Hx Hw") as "H". by iExists γ,η,κ.
  Qed.

  Theorem after_render_error :
    ⊢ |==> ∃ γ η κ, root γ source ∗
      ⌜lookup (final Malformed) = Some new_release⌝ ∗
      edit_state γ heap η (final Malformed) (Some worker_error) ∗
      export_table (Ticket:=unit) (Id:=nat) (B:=unit) κ ∅.
  Proof.
    iMod (all_outcomes Malformed) as (γ η κ) "(Hx & _ & Hw & Htable)".
    iModIntro. iExists γ,η,κ. rewrite final_closed. iFrame. done.
  Qed.
End Bootstrap.
