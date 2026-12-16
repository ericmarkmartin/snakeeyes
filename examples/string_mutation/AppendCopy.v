From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.Examples.StringMutation Require Import Code.

(* The generated client forwards the exact result of Py_NewRef to
   the consuming operation. Ownership of the extra reference is a
   property of the two linked calls. *)
Lemma wp_append_copy_body `{!refinedcG Σ} client add retain (p q : loc) (R : iProp Σ) :
  fntbl_entry client (impl_client_append_copy add retain) -∗
  WP call_ptr retain q {{ v, WP Call (Val add) [Val p; Val v] {{ _, R }} }} -∗
  WP call_pair client p q {{ _, R }}.
Proof.
  iIntros "Hfn Hnew".
  iApply (wp_pair with "Hfn"). iIntros (first second blocks Hfirst Hsecond) "Hfirst Hsecond".
  rewrite /subst_stmt /subst_l /subst /=.
  wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_deref with "Hfirst");
    [by right|apply val_to_of_loc|exact Hfirst|apply val_of_loc_n_length|].
  iNext. iIntros (st) "Hfirst". rewrite mem_cast_id_loc.
  iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_deref with "Hsecond");
    [by right|apply val_to_of_loc|exact Hsecond|apply val_of_loc_n_length|].
  iNext. iIntros (st') "Hsecond". rewrite mem_cast_id_loc.
  iApply (wp_wand with "Hnew"). iIntros (v) "Hadd".
  iApply (wp_wand with "Hadd"). iIntros (ignored) "HR".
  iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
  iSplitL "Hfirst". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
  iSplitL "Hsecond". { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
  done.
Qed.
