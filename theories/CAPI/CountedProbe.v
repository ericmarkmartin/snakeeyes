From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Ownership Indicator OptionalObject GraphIndicator
  CountedGraph CountedProbe.
From SnakeEyes.CAPI Require Import Binding Exception OptionalObject HandleTable HandleDrop
  RootPointer.
Require SnakeEyes.CAPI.ProbeLink.

Section Probe.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation entry := (graph_occurred γ ρ).

  Definition probes := ProbeLink.returns tab entry.

  Context {W : Type}.
  Section Abstract.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable kind : W -> Id -> Id.
  Local Notation class_at := (λ w e, ptr (kind w e)).

  Lemma wp_probe fn w err :
    Iris.Indicator.occurred_spec runtime kind (@eq (option Id)) entry -∗
    probes fn -∗ runtime w err -∗
    WP Call (Val fn) [] {{ v,
      ⌜indicator_value class_at w err v⌝ ∗ pointer_test v (present err) ∗ runtime w err }}.
  Proof. exact (ProbeLink.wp_probe tab entry runtime kind fn w err). Qed.

  Theorem occurred_api fn :
    Iris.Indicator.occurred_spec runtime kind (@eq (option Id)) entry -∗
    probes fn -∗ occurred_spec runtime class_at fn.
  Proof. exact (ProbeLink.occurred_api tab entry runtime kind fn). Qed.

  End Abstract.

  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable rs : gmultiset Id.
  Local Notation state := (λ w, counted_state γ ρ heap extra w rs).
  Local Notation kind_at := (λ w, pending_class (heap w)).

  Lemma counted_api fn :
    probes fn -∗ occurred_spec state (λ w e, ptr (kind_at w e)) fn.
  Proof.
    iIntros "H". iApply (occurred_api state kind_at fn with "[] H").
    iApply counted_occurred.
  Qed.

  Lemma counted_branch fn :
    probes fn -∗ indicator_spec state pointer_test (indicator_entry fn).
  Proof.
    iIntros "H". iApply (ProbeLink.branch tab entry state kind_at fn with "[] H").
    iApply counted_occurred.
  Qed.
End Probe.
