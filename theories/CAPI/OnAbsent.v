From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract RequiredResult.
From SnakeEyes.CAPI Require Import Binding Forward Stack OptionalObject OptionalBranches.

Local Open Scope string_scope.
Local Open Scope list_scope.

Definition return_saved (tmp : loc) := (Return (use{PtrOp} (Val tmp)))%E.
Definition report_absent (api : loc) (_ : loc) := Return (Call (Val api) []).

Definition on_absent params local fn api probe report :=
  branches params local fn api probe return_saved return_saved (report_absent report).

Section Branches.
  Context `{!refinedcG Σ}.

  Lemma return_saved_ok Φ : terminal return_saved Φ Φ.
  Proof.
    iIntros (blocks tmp v args Htmp Hwidth Hcast) "Hargs Htmp H".
    rewrite /return_saved. wps_bind.
    iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Htmp". rewrite Hcast.
    iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
  Qed.

  (* The report call has no arguments. Reusing the saved value in
     the first two branches requires no conversion or reference copy. *)
  Definition complete probe report :=
    finish pointer_test pointer_test (indicator_entry probe) (indicator_entry report).

  Theorem wp_on_absent params local fn api probe report client vs (Φ : val -> iProp Σ) :
    on_absent params local fn api probe report -> Forall2 well_typed vs params ->
    fntbl_entry client fn -∗
    WP Call (Val api) (Val <$> vs) {{ v, run (complete probe report) v Φ }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    intros Hbody Hvs.
    apply (wp_branches params local fn api probe return_saved return_saved
      (report_absent report) client vs Φ Φ (λ _,run (indicator_entry report) tt Φ)
      Φ Hbody Hvs (return_saved_ok Φ) (return_saved_ok Φ)).
    iIntros (blocks tmp v args Htmp Hwidth Hcast) "Hargs Htmp H".
    rewrite /report_absent. wps_bind. iApply (wp_wand with "H"). iIntros (r) "H".
    iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
  Qed.
End Branches.
