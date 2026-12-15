From caesium Require Import proofmode.
Local Open Scope string_scope.

Definition nullary_function (body : stmt) : function :=
  {| f_args := []; f_local_vars := []; f_init := "#0"; f_code := {["#0" := body]} |}.

Section Client.
  Context `{!refinedcG Σ}.

  Lemma wp_nullary (client : loc) body (Φ : val -> iProp Σ) :
    fntbl_entry client (nullary_function body) -∗
    (∀ blocks : gmap label stmt, WPs subst_stmt [] body {{ blocks, Φ }}) -∗
    WP Call (Val client) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc | constructor |].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    simpl. iExists Φ. iSplitL "Hbody"; last (iIntros (v) "Hv"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
    iNext. iApply "Hbody".
  Qed.

  Lemma wp_forward_nullary (client api : loc) (Φ : val -> iProp Σ) :
    fntbl_entry client (nullary_function (Return (Call (Val api) []))) -∗
    WP Call (Val api) [] {{ Φ }} -∗ WP Call (Val client) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hapi". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_wand with "Hapi"). iIntros (v) "Hv".
    iApply wps_return. done.
  Qed.
End Client.

(* A parameterless client may have branches and multiple basic blocks.
   It has no stack storage to recover when the continuation returns. *)
Lemma wp_nullary_blocks `{!refinedcG Σ} fn (client : loc) (Φ : val -> iProp Σ) :
  f_args fn = [] -> f_local_vars fn = [] ->
  fntbl_entry client fn -∗
  WPs Goto (f_init fn) {{ subst_stmt [] <$> f_code fn, Φ }} -∗
  WP Call (Val client) [] {{ Φ }}.
Proof.
  iIntros (Hargs Hlocals) "Hfn Hbody".
  iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|by rewrite Hargs|].
  rewrite Hargs Hlocals. iNext. iIntros (args locals _) "Hargs Hlocals".
  iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
  iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
  simpl. iExists Φ. iSplitL "Hbody"; first done. iIntros (v) "H". by iFrame.
Qed.
