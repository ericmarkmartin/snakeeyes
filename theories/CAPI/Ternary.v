From caesium Require Import proofmode.
Local Open Scope string_scope.

(* A pointer, a key (object pointer or signed index), and a pointer. *)
Definition call_three (f p : loc) (key : val) (q : loc) : expr :=
  Call (Val f) [Val p; Val key; Val q].

Definition three_function (ot : op_type) (body : stmt) : function :=
  {| f_args := [("receiver", void*); ("key", ot_layout ot); ("value", void*)];
     f_local_vars := []; f_init := "#0"; f_code := {["#0" := body]} |}.

Definition return_three (target : loc) (ot : op_type) :=
  (Return (Call (Val target)
     [@{expr} use{PtrOp} ("receiver"); use{ot} ("key"); use{PtrOp} ("value") ]))%E.

Definition three_env (a b c : loc) :=
  [("receiver", val_of_loc a); ("key", val_of_loc b); ("value", val_of_loc c)].

Section Three.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_three client ot body p key q Φ :
    has_layout_val key (ot_layout ot) ->
    fntbl_entry client (three_function ot body) -∗
    (∀ a b c (blocks : gmap label stmt),
       ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (ot_layout ot)⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ key -∗ c ↦ val_of_loc q -∗
       WPs subst_stmt (three_env a b c) body
       {{ blocks, λ v, a ↦|void*| ∗ b ↦|ot_layout ot| ∗ c ↦|void*| ∗ Φ v }}) -∗
    WP call_three client p key q {{ Φ }}.
  Proof.
    iIntros (Hkey) "Hfn Hbody".
    iApply (wp_call (val_of_loc client) [val_of_loc p; key; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; first done.
      constructor; [apply val_of_loc_n_length | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? lastarg ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|ot_layout ot| ∗ c ↦|void*| ∗ Φ v)%I).
      iSplitL "Ha Hb Hc Hbody".
      + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
        iNext. iApply ("Hbody" with "[] [] [] Ha Hb Hc"); done.
      + iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame.
  Qed.

  Lemma wps_return_three target ot p key q a b c blocks Φ :
    has_layout_val key (ot_layout ot) -> mem_cast_id key ot ->
    has_layout_loc a void* -> has_layout_loc b (ot_layout ot) -> has_layout_loc c void* ->
    a ↦ val_of_loc p -∗ b ↦ key -∗ c ↦ val_of_loc q -∗
    WP call_three target p key q {{ Φ }} -∗
    WPs subst_stmt (three_env a b c) (return_three target ot)
      {{ blocks, λ v, a ↦|void*| ∗ b ↦|ot_layout ot| ∗ c ↦|void*| ∗ Φ v }}.
  Proof.
    iIntros (Hkey Hcast Ha Hb Hc) "Ha Hb Hc Hcall".
    rewrite /return_three /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hb"); [by right | apply val_to_of_loc | exact Hb | exact Hkey |].
    iNext. iIntros (st') "Hb". rewrite Hcast.
    iApply (wp_deref with "Hc");
      [by right | apply val_to_of_loc | exact Hc | apply val_of_loc_n_length |].
    iNext. iIntros (st'') "Hc". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Hv". iSplitL "Ha".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - iSplitL "Hb"; [iExists key | iExists (val_of_loc q)]; iFrame; eauto using val_of_loc_n_length.
  Qed.

  Lemma wp_forward_three client target ot p key q Φ :
    has_layout_val key (ot_layout ot) -> mem_cast_id key ot ->
    fntbl_entry client (three_function ot (return_three target ot)) -∗
    WP call_three target p key q {{ Φ }} -∗ WP call_three client p key q {{ Φ }}.
  Proof.
    iIntros (Hkey Hcast) "Hfn Hapi". iApply (wp_three with "Hfn"); first done.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    iApply (wps_return_three with "Ha Hb Hc Hapi"); done.
  Qed.
End Three.
