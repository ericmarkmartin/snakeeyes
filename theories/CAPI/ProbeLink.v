From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Indicator OptionalObject RequiredResult.
From SnakeEyes.CAPI Require Import Binding Exception OptionalObject HandleTable HandleDrop
  RootPointer.

Section Probe.
  Context `{!refinedcG Σ} {Id : Type}.
  Variable tab : table Id.
  Variable entry : binding Σ unit (option Id).
  Local Notation ptr := (address tab).

  (* A borrowed exception class gives a client permission to test
     the returned pointer. The indicator retains the exception root. *)
  Definition returns (fn : loc) : iProp Σ :=
    (□ ∀ Φ, run entry tt Φ -∗ WP Call (Val fn) [] {{ v,
       ∃ key, ⌜val_to_loc v = Some (location tab key)⌝ ∗ checked v ∗ Φ key }})%I.

  Context {W : Type}.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable kind : W -> Id -> Id.
  Local Notation class_at := (λ w e, ptr (kind w e)).

  Lemma wp_probe fn w err :
    Iris.Indicator.occurred_spec runtime kind (@eq (option Id)) entry -∗
    returns fn -∗ runtime w err -∗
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
    returns fn -∗ occurred_spec runtime class_at fn.
  Proof.
    iIntros "#Hread #Hprobe !>" (w err) "Hw".
    iPoseProof (wp_probe fn w err with "Hread Hprobe Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & _ & $)".
  Qed.

  Theorem branch fn :
    Iris.Indicator.occurred_spec runtime kind (@eq (option Id)) entry -∗
    returns fn -∗ indicator_spec runtime pointer_test (indicator_entry fn).
  Proof.
    iIntros "#Hread #Hprobe !>" (w err) "Hw".
    iPoseProof (wp_probe fn w err with "Hread Hprobe Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "(_ & $ & $)".
  Qed.

  (* A reporting service can return a null handle while transferring
     the sole new exception reference to the indicator. *)
  Lemma reporter missing fn :
    report_spec entry runtime eq missing -∗ returns fn -∗
    report_spec (indicator_entry fn) runtime pointer_value missing.
  Proof.
    iIntros "#Hreport #Hreturn !>" (w) "Hw".
    iPoseProof ("Hreport" with "Hw") as "H".
    iApply (wp_wand with "(Hreturn H)"). iIntros (v) "H".
    iDestruct "H" as (key Hv) "(_ & -> & $)". done.
  Qed.
End Probe.
