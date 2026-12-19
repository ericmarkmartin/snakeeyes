From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CPython Require Import IndexBounds UnicodeMaximum UnicodeModifiable UnicodeWriteFrame
  UnicodeWriteGuard UnicodeWriteSlot UnicodeWriteLimit UnicodeWrite UnicodeWriteApi UnicodeMutable.

Local Open Scope Z_scope.

(* An invalid index takes priority over a code point wider than the row. *)
Definition private_problem c (data : cells) i ch :=
  if in_range i (Z.of_nat (length data)) then width_error c ch else Some InvalidIndex.

Lemma private_failure c data i ch why :
  private_problem c data i ch = Some why -> why = InvalidIndex ∨ why = TooWide.
Proof.
  rewrite /private_problem /width_error. destruct (in_range _ _).
  - case_decide; [by intros [= <-]; right|discriminate].
  - by intros [= <-]; left.
Qed.

Section Failure.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma wp_write_private_failure e m links api p iv cv i ch c flags data why P :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    private_problem c data i ch = Some why ->
    write_entries e m links api c -∗ mutable_text p (mo_base m) c flags data -∗
    write_report e why P -∗
    WP unicode_write api p iv cv {{ v,
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ mutable_text p (mo_base m) c flags data ∗ P }}.
  Proof.
    iIntros (Hi Hch Hwhy) "Hentries (%Hflags & Hheader & Hcells) Hreport".
    iApply (wp_PyUnicode_WriteChar e m links api p iv cv i ch (unhashed (mo_base m) c)
      flags (Z.of_nat (length data)) emp c _ Hi Hch with "Hentries").
    rewrite /write_access /write_problem (unhashed_compact _ c Hflags) /modify_error
      unhashed_modifiable. rewrite /private_problem in Hwhy. rewrite Hwhy.
    iFrame "Hheader". iSplit; first by iPureIntro; lia.
    iSplitR; first done. iSplitR.
    { destruct (in_range _ _); last done.
      iSplit; first by iPureIntro; apply new_write_class.
      iSplit; iApply valid_integer_field. }
    iIntros "[Hheader _]". iApply (write_report_wand with "Hreport").
    iIntros "HP". iSplit; first done. iFrame. done.
  Qed.

End Failure.
