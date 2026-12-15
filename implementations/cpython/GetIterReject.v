From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Iteration.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReferenceTemps BufferRequest TypeError GetIterCode
  GetIterFrame GetIterValidate.

Local Open Scope string_scope.

Definition invalid_iterator_text k :=
  abstract_bytes
    (match k with
     | Synchronous => "iter() returned non-iterator of type '%.100s'"
     | Asynchronous => "aiter() returned not an async iterator of type '%.100s'"
     end).

Definition gi_clear e k f :=
  (Val (gi_dst f) <-{PtrOp} &(Val (gi_res f));
   Val (gi_old f) <-{PtrOp} use{PtrOp} (!{PtrOp} (Val (gi_dst f)));
   !{PtrOp} (Val (gi_dst f)) <-{PtrOp} NULL;
   expr: release_local (gi_decref e) (gi_old f); Goto (gi_label k "#8" "#4"))%E.

Section Reject.
  Context `{!refinedcG Σ}.

  (* The invalid new reference survives formatting. Py_SETREF then
     writes NULL through its saved destination before the release. *)
  Lemma wps_gi_reject e k f r Q (Φ : val -> iProp Σ) :
    has_layout_loc (gi_res f) void* ->
    fntbl_entry (te_type (gi_error e)) impl_Py_TYPE -∗
    type_error_fields (gi_error e) (gi_bad e) (invalid_iterator_text k) r Q -∗
    gi_idle f -∗ gi_temporaries f -∗ gi_res f ↦ val_of_loc r -∗
    (Q -∗ WP call_ptr (gi_decref e) r {{ _, Φ (val_of_loc NULL_loc) }}) -∗
    WPs Goto (gi_label k "#7" "#3") {{gi_blocks e k f, gi_post f Φ}}.
  Proof.
    iIntros (Hr) "#Htype Hfields Hidle [Ho Hd] Hr Hdrop".
    iApply (wps_goto _ _ _ (expr: type_error_expr (gi_error e) (gi_bad e) (gi_res f);
      Goto (gi_label k "#9" "#5"))%E); first by destruct k.
    iNext. wps_bind.
    iPoseProof (wp_type_error_expr _ _ _ _ _ _ Hr with "Htype Hr Hfields") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (unused) "[Hr HQ]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    iApply (wps_goto _ _ _ (gi_clear e k f)); first by destruct k.
    iNext. rewrite /gi_clear.
    iApply (wps_save_ref _ _ _ _ _ _ _ Hr with "Hd Ho Hr"). iIntros (Ho Hd) "Hd Ho Hr".
    iApply (wps_replace_ref _ _ _ _ _ _ _ Hd Hr with "Hd Hr"); first apply val_of_loc_n_length.
    iIntros "Hd Hr".
    iApply (wps_release_local _ _ _ _ _ _ _ Ho with "Ho (Hdrop HQ)"). iIntros "Ho HΦ".
    iApply (wps_goto _ _ _ (IfS (IntOp i32) None (Val (i2v 0 i32))
      (Goto (gi_label k "#9" "#5")) (Goto (gi_label k "#10" "#6")))); first by destruct k.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto (gi_label k "#6" "#2"))); first by destruct k. iNext.
    by iApply (wps_gi_return _ _ _ _ _ _ Hr (val_to_of_loc _) with "Hidle [$Ho $Hd] Hr HΦ").
  Qed.
End Reject.
