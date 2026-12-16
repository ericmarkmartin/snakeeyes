From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Ownership Indicator OptionalObject GraphIndicator
  CountedGraph CountedProbe.
From SnakeEyes.CAPI Require Import Binding Exception OptionalObject HandleTable HandleDrop
  RootPointer.

Section Probe.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation entry := (graph_occurred γ ρ).

  (* A borrowed exception class gives a client permission to test
     the returned pointer. The indicator retains the exception root. *)
  Definition probes (fn : loc) : iProp Σ :=
    (□ ∀ Φ, run entry tt Φ -∗ WP Call (Val fn) [] {{ v,
       ∃ key, ⌜val_to_loc v = Some (location tab key)⌝ ∗ checked v ∗ Φ key }})%I.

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
  Proof.
    iIntros "#Hread #Hprobe Hw".
    iPoseProof ("Hread" with "Hw") as "H".
    iApply (wp_wand with "(Hprobe H)"). iIntros (v) "H".
    iDestruct "H" as (key Hv) "(Ht & %He & $)".
    unfold observed in He. subst key.
    destruct err as [e|].
    - have Hnz := nonnull tab (kind w e).
      iSplit; first done. iExists (class_at w e). iSplit; first done. by iApply "Ht".
    - iSplit; first done. iExists NULL_loc. iSplit; first done. iApply wp_if_precond_null.
  Qed.

  Theorem occurred_api fn :
    Iris.Indicator.occurred_spec runtime kind (@eq (option Id)) entry -∗
    probes fn -∗ occurred_spec runtime class_at fn.
  Proof.
    iIntros "#Hread #Hprobe !>" (w err) "Hw".
    iPoseProof (wp_probe fn w err with "Hread Hprobe Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & _ & $)".
  Qed.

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
    iIntros "#Hprobe !>" (w err) "Hw".
    iPoseProof (wp_probe state kind_at fn w err with "[] Hprobe Hw") as "H".
    - iApply counted_occurred.
    - iApply (wp_wand with "H"). by iIntros (v) "(_ & $ & $)".
  Qed.
End Probe.
