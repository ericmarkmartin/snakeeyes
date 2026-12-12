From caesium Require Import proofmode.
Local Open Scope string_scope.

Definition call_pair (f p q : loc) : expr := Call (Val f) [Val p; Val q].

Definition pair_function (body : stmt) : function :=
  {| f_args := [("receiver", void*); ("value", void*)]; f_local_vars := [];
     f_init := "#0";
     f_code := {["#0" := body]} |}.

Definition binary_forwarder (target : loc) : function :=
  pair_function (Return (Call (Val target)
       [@{expr} use{PtrOp} ("receiver"); use{PtrOp} ("value") ]))%E.

(* The two stack slots are distinct even when the argument values alias. *)
Lemma wp_pair `{!refinedcG Σ} client p q body (Φ : val -> iProp Σ) :
  fntbl_entry client (pair_function body) -∗
  (∀ first second (blocks : gmap label stmt),
    ⌜has_layout_loc first void*⌝ -∗ ⌜has_layout_loc second void*⌝ -∗
    first ↦ val_of_loc p -∗ second ↦ val_of_loc q -∗
    WPs subst_stmt [("receiver", val_of_loc first); ("value", val_of_loc second)] body
      {{ blocks, λ v, first ↦|void*| ∗ second ↦|void*| ∗ Φ v }}) -∗
  WP call_pair client p q {{ Φ }}.
Proof.
  iIntros "Hfn Hbody".
  iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
  - apply val_to_of_loc.
  - constructor; first apply val_of_loc_n_length.
    constructor; [apply val_of_loc_n_length | constructor].
  - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    inversion Hlayout as [|first ? rest ? Hfirst Hrest]; subst.
    inversion Hrest as [|second ? tail ? Hsecond Htail]; subst.
    inversion Htail; subst. simpl.
    iDestruct "Hargs" as "(Hfirst & Hsecond & _)".
    iExists (λ v, (first ↦|void*| ∗ second ↦|void*| ∗ Φ v)%I).
    iSplitL "Hfirst Hsecond Hbody".
    + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
      iNext. iApply ("Hbody" with "[] [] Hfirst Hsecond"); done.
    + iIntros (v) "(Hfirst & Hsecond & Hv)". by iFrame.
Qed.

Lemma wp_forward_pair `{!refinedcG Σ} client target p q (Φ : val -> iProp Σ) :
  fntbl_entry client (binary_forwarder target) -∗
  WP call_pair target p q {{ Φ }} -∗ WP call_pair client p q {{ Φ }}.
Proof.
  iIntros "Hfn Hapi". iApply (wp_pair with "Hfn").
  iIntros (first second blocks Hfirst Hsecond) "Hfirst Hsecond".
  rewrite /subst_stmt /subst_l /subst /=.
  wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_deref with "Hfirst");
    [by right | apply val_to_of_loc | exact Hfirst | apply val_of_loc_n_length |].
  iNext. iIntros (st) "Hfirst". rewrite mem_cast_id_loc.
  iApply (wp_deref with "Hsecond");
    [by right | apply val_to_of_loc | exact Hsecond | apply val_of_loc_n_length |].
  iNext. iIntros (st') "Hsecond". rewrite mem_cast_id_loc.
  iApply (wp_wand with "Hapi"). iIntros (v) "Hv". iApply wps_return.
  iFrame "Hv". iSplitL "Hfirst".
  * iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  * iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length.
Qed.
