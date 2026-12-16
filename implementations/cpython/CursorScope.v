From caesium Require Import proofmode.
Require SnakeEyes.CAPI.VaList.

Section Bridge.
  Context `{!refinedcG Σ}.
  Variable project : VaList.projection Σ.
  Variable arguments : list VaList.argument.
  Variable worker : loc -> expr.

  (* The worker borrows the original cursor. It may use a private
     copy, but must return this cursor with its original projection. *)
  Definition scoped_worker (P : iProp Σ) : iProp Σ :=
    (∀ cursor, VaList.active project cursor arguments -∗
      WP worker cursor {{ _, VaList.active project cursor arguments ∗ P }})%I.

  (* ABI premise for a call whose result the caller discards. Any
     marshalling and argument validation must precede this boundary.
     No exception, output or pointee property is assumed here. *)
  Definition cursor_scope (entry : expr) :=
    (□ ∀ P, scoped_worker P -∗ WP entry {{ _, P }})%I.

  Lemma wp_scoped_result entry P Q :
    cursor_scope entry -∗ scoped_worker P -∗ (P -∗ Q) -∗ WP entry {{ _, Q }}.
  Proof.
    iIntros "#Hscope Hrun Hnext".
    iApply (wp_wand with "(Hscope Hrun)"). iIntros (r) "HP". by iApply "Hnext".
  Qed.
End Bridge.
