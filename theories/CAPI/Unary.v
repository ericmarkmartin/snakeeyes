From caesium Require Import proofmode.
Local Open Scope string_scope.

Definition call_ptr (f p : loc) : expr := Call (Val f) [Val p].

(* Shape of a single-block function used by the call rule below. *)
Definition unary_function (arg : var_name) (body : stmt) : function :=
  {| f_args := [(arg, void*)]; f_local_vars := [];
     f_code := {["#0" := body]}; f_init := "#0" |}.

Section Client.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* Caesium puts an argument in a fresh stack slot. Transfer it back to the
     call rule at return, so the caller only sees the C return value. *)
  Lemma wp_unary f p arg body Φ :
    fntbl_entry f (unary_function arg body) -∗
    (∀ frame (blocks : gmap label stmt), ⌜has_layout_loc frame void*⌝ -∗
       frame ↦ val_of_loc p -∗
       WPs subst_stmt [(arg, val_of_loc frame)] body
       {{ blocks, λ v, frame ↦|void*| ∗ Φ v }}) -∗
    WP call_ptr f p {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    have Hptr : has_layout_val (val_of_loc p) void* by apply val_of_loc_n_length.
    iApply (wp_call (val_of_loc f) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact Hptr | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|frame ? tail ? Hframe Htail]; subst.
      inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Harg _]".
      iExists (λ v, (frame ↦|void*| ∗ Φ v)%I).
      iSplitL "Harg Hbody".
      + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
        iNext. iApply ("Hbody" with "[] Harg"). done.
      + iIntros (v) "[Harg Hpost]". iFrame.
  Qed.

  (* A direct return of a unary API call preserves its postcondition. *)
  Lemma wp_forward_ptr client (target : loc) p Φ :
    fntbl_entry client (unary_function "receiver" (Return (Call (Val target) [@{expr} use{PtrOp} ("receiver") ]))%E) -∗
    WP call_ptr target p {{ Φ }} -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn Hsize". iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hsize"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Hv". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

  (* Discard the scalar return and pass its postcondition to a nullary query. *)
  Lemma wp_after_unary client (query convert p : loc) Φ (Ψ : val -> iProp Σ) :
    fntbl_entry client (unary_function "receiver"
      (expr: (Call (Val convert) [@{expr} use{PtrOp} ("receiver") ]) ;
       Return (Call (Val query) [@{expr} ]))%E) -∗
    WP call_ptr convert p {{ Ψ }} -∗
    (∀ r, Ψ r -∗ WP Call (Val query) [] {{ Φ }}) -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hclient Hcall Hquery". iApply (wp_unary with "Hclient").
    iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hconverted".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "(Hquery Hconverted)"). iIntros (v) "Hv".
    iApply wps_return. iFrame "Hv". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

End Client.

(* A C integer argument has its own layout and load operation. *)
Definition scalar_function (it : int_type) (body : stmt) : function :=
  {| f_args := [("value", it_layout it)]; f_local_vars := []; f_init := "#0";
     f_code := {["#0" := body]} |}.

Definition scalar_forwarder (it : int_type) (target : loc) :=
  scalar_function it (Return (Call (Val target) [@{expr} use{IntOp it} ("value") ]))%E.

Section Scalar.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ Ψ : val -> iProp Σ).

  Lemma wp_scalar it client body value n Φ :
    val_to_Z value it = Some n ->
    fntbl_entry client (scalar_function it body) -∗
    (∀ frame (blocks : gmap label stmt), ⌜has_layout_loc frame (it_layout it)⌝ -∗
       frame ↦ value -∗ WPs subst_stmt [("value", val_of_loc frame)] body
       {{ blocks, λ v, frame ↦|it_layout it| ∗ Φ v }}) -∗
    WP Call (Val client) [Val value] {{ Φ }}.
  Proof.
    iIntros (Hvalue) "Hfn Hbody".
    have Hv := val_to_Z_length _ _ _ Hvalue.
    iApply (wp_call (val_of_loc client) [value] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact Hv | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|frame ? tail ? Hframe Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Harg _]".
      iExists (λ v, (frame ↦|it_layout it| ∗ Φ v)%I).
      iSplitL "Harg Hbody".
      + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
        iNext. iApply ("Hbody" with "[] Harg"). done.
      + iIntros (v) "[Harg Hv]". by iFrame.
  Qed.

  Lemma wp_forward_scalar it client (target : loc) value n Φ :
    val_to_Z value it = Some n ->
    fntbl_entry client (scalar_forwarder it target) -∗
    WP Call (Val target) [Val value] {{ Φ }} -∗ WP Call (Val client) [Val value] {{ Φ }}.
  Proof.
    iIntros (Hvalue) "Hfn Hapi". have Hv := val_to_Z_length _ _ _ Hvalue.
    iApply (wp_scalar _ _ _ _ n with "Hfn"); first done.
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg"); [by right | apply val_to_of_loc | exact Hframe | exact Hv |].
    iNext. iIntros (st) "Harg". rewrite (mem_cast_id_int _ _ _ Hvalue).
    iApply (wp_wand with "Hapi"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Hv". iExists value. by iFrame.
  Qed.

  Lemma wp_nested_scalar it client (inner outer : loc) value n Φ Ψ :
    val_to_Z value it = Some n ->
    fntbl_entry client (scalar_function it (Return (Call (Val outer)
      [@{expr} Call (Val inner) [@{expr} use{IntOp it} ("value") ] ]))%E) -∗
    WP Call (Val inner) [Val value] {{ Ψ }} -∗
    (∀ v, Ψ v -∗ WP Call (Val outer) [Val v] {{ Φ }}) -∗
    WP Call (Val client) [Val value] {{ Φ }}.
  Proof.
    iIntros (Hvalue) "Hfn Hinner Houter". have Hv := val_to_Z_length _ _ _ Hvalue.
    iApply (wp_scalar _ _ _ _ n with "Hfn"); first done.
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg"); [by right | apply val_to_of_loc | exact Hframe | exact Hv |].
    iNext. iIntros (st) "Harg". rewrite (mem_cast_id_int _ _ _ Hvalue).
    iApply (wp_wand with "Hinner"). iIntros (v) "Hv".
    iApply (wp_wand with "(Houter Hv)"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". iExists value. by iFrame.
  Qed.
End Scalar.
