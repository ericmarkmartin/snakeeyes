From caesium Require Import proofmode.
Local Open Scope string_scope.

Definition call_index (f p : loc) (index : val) : expr :=
  Call (Val f) [Val p; Val index].

Definition indexed_function (it : int_type) (body : stmt) : function :=
  {| f_args := [("receiver", void*); ("index", it_layout it)]; f_local_vars := [];
     f_init := "#0";
     f_code := {["#0" := body]} |}.

Definition int_forwarder (it : int_type) (target : loc) : function :=
  indexed_function it (Return (Call (Val target)
       [@{expr} use{PtrOp} ("receiver"); use{IntOp it} ("index") ]))%E.

Lemma wp_indexed `{!refinedcG Σ} (it : int_type) client p index n body (Φ : val -> iProp Σ) :
  val_to_Z index it = Some n ->
  fntbl_entry client (indexed_function it body) -∗
  (∀ a b (blocks : gmap label stmt),
    ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout it)⌝ -∗
    a ↦ val_of_loc p -∗ b ↦ index -∗
    WPs subst_stmt [("receiver", val_of_loc a); ("index", val_of_loc b)] body
      {{ blocks, λ v, a ↦|void*| ∗ b ↦|it_layout it| ∗ Φ v }}) -∗
  WP call_index client p index {{ Φ }}.
Proof.
  iIntros (Hindex) "Hfn Hbody".
  have Hv := val_to_Z_length _ _ _ Hindex.
  iApply (wp_call (val_of_loc client) [val_of_loc p; index] with "Hfn").
  - apply val_to_of_loc.
  - constructor; first apply val_of_loc_n_length. constructor; [exact Hv | constructor].
  - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
    inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
    iDestruct "Hargs" as "(Ha & Hb & _)".
    iExists (λ v, (a ↦|void*| ∗ b ↦|it_layout it| ∗ Φ v)%I).
    iSplitL "Ha Hb Hbody".
    + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
      iNext. iApply ("Hbody" with "[] [] Ha Hb"); done.
    + iIntros (v) "(Ha & Hb & Hv)". by iFrame.
Qed.

Lemma wp_forward_int `{!refinedcG Σ} (it : int_type) client target p index n (Φ : val -> iProp Σ) :
  val_to_Z index it = Some n ->
  fntbl_entry client (int_forwarder it target) -∗
  WP call_index target p index {{ Φ }} -∗ WP call_index client p index {{ Φ }}.
Proof.
  iIntros (Hindex) "Hfn Hapi". iApply (wp_indexed _ _ _ _ n with "Hfn"); first done.
  iIntros (a b blocks Ha Hb) "Ha Hb".
  have Hv := val_to_Z_length _ _ _ Hindex.
  rewrite /subst_stmt /subst_l /subst /=.
  wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_deref with "Ha");
    [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
  iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
  iApply (wp_deref with "Hb"); [by right | apply val_to_of_loc | exact Hb | exact Hv |].
  iNext. iIntros (st') "Hb". rewrite (mem_cast_id_int _ _ _ Hindex).
  iApply (wp_wand with "Hapi"). iIntros (v) "Hv". iApply wps_return.
  iFrame "Hv". iSplitL "Ha".
  * iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  * iExists index. by iFrame.
Qed.

Definition index_forwarder := int_forwarder ssize_t.
Lemma wp_forward_index `{!refinedcG Σ} client target p index n (Φ : val -> iProp Σ) :
  val_to_Z index ssize_t = Some n ->
  fntbl_entry client (index_forwarder target) -∗
  WP call_index target p index {{ Φ }} -∗ WP call_index client p index {{ Φ }}.
Proof. apply (wp_forward_int ssize_t). Qed.
