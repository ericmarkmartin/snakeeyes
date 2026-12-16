From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed StringMutation.
From SnakeEyes.CPython Require Import IndexBounds UnicodeClass UnicodeMaximum UnicodeModifiable
  UnicodeWriteFrame UnicodeWriteGuard UnicodeWriteSlot UnicodeWriteLimit UnicodeWrite
  UnicodeWriteApi UnicodeMutable.
From SnakeEyes.Examples.StringMutation Require Import Code Fill.

Local Open Scope Z_scope.

Section Early.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma wp_write_too_wide e m links api p iv cv i ch c flags data P :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    in_range i (Z.of_nat (length data)) = true -> ch > class_limit c ->
    write_entries e m links api c -∗ mutable_text p (mo_base m) c flags data -∗
    write_report e TooWide P -∗
    WP unicode_write api p iv cv {{ v,
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ mutable_text p (mo_base m) c flags data ∗ P }}.
  Proof.
    iIntros (Hi Hch Hin Hwidth) "Hentries (%Hflags & Hheader & Hcells) Hreport".
    iApply (wp_PyUnicode_WriteChar e m links api p iv cv i ch (unhashed (mo_base m) c)
      flags (Z.of_nat (length data)) emp c _ Hi Hch with "Hentries").
    rewrite /write_access /write_problem (unhashed_compact _ c Hflags) Hin /modify_error
      unhashed_modifiable /width_error decide_True; last done.
    iFrame "Hheader". iSplit; first by iPureIntro; lia.
    iSplitR; first done. iSplitR.
    { iSplit; first by iPureIntro; apply new_write_class.
      iSplit; iApply valid_integer_field. }
    iIntros "[Hheader _]". iApply (write_report_wand with "Hreport").
    iIntros "HP". iSplit; first done. iFrame. done.
  Qed.

  (* A too-wide value is rejected at the first position. The payload
     stays private and the proof needs no entry for the read function. *)
  Theorem wp_fill_too_wide e m links client get write p nv jv cv index ch c flags data P :
    val_to_Z nv i64 = Some (Z.of_nat (length data)) -> val_to_Z jv i64 = Some index ->
    val_to_Z cv u32 = Some ch -> ch > class_limit c -> data ≠ [] ->
    fntbl_entry client (impl_client_fill_read get write) -∗
    write_entries e m links write c -∗ mutable_text p (mo_base m) c flags data -∗
    write_report e TooWide P -∗
    WP fill_read client p nv jv cv {{ v, ⌜val_to_Z v u32 = Some (max_int u32)⌝ ∗
      mutable_text p (mo_base m) c flags data ∗ P }}.
  Proof.
    iIntros (Hn Hj Hch Hwidth Hdata) "Hfn #Hentries Hrow Hreport".
    iApply (wp_fill_read _ _ _ _ _ _ _ _ _ _
      (λ i, (⌜i = 0⌝ ∗ mutable_text p (mo_base m) c flags data ∗ write_report e TooWide P)%I)
      _ Hn Hj Hch with "Hfn [] [$Hrow $Hreport] []"); try done.
    - iIntros "!>" (i iv Hi Hv) "(_ & Hrow & Hreport)".
      have Hin : in_range i (Z.of_nat (length data)) = true
        by rewrite /in_range bool_decide_eq_true.
      iPoseProof (wp_write_too_wide _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hch Hin Hwidth
        with "Hentries Hrow Hreport") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[Hr Hrest]".
      iRight. iFrame "Hr". iSplit; done.
    - iIntros "[%H _]". exfalso. destruct data; [done|rewrite length_cons in H; lia].
  Qed.
End Early.
