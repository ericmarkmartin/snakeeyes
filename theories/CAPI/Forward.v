From caesium Require Import proofmode.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* A direct C forwarding client can have any mixture of integer and
   pointer arguments. Check both the stack layouts and the actual loads. *)
Definition parameter := (var_name * op_type)%type.
Definition stack_arg (a : parameter) := (a.1, ot_layout a.2).
Definition load_arg (a : parameter) (l : loc) : expr := (use{a.2} (Val l))%E.
Definition well_typed (v : val) (a : parameter) :=
  has_layout_val v (ot_layout a.2) /\ mem_cast_id v a.2.

Definition finish_call (discard : bool) (e : expr) : stmt :=
  if discard then (expr: e ; Return (Val VOID))%E else Return e.

Definition direct_client discard (params : list parameter) (api : loc) : function :=
  {| f_args := stack_arg <$> params; f_local_vars := []; f_init := "#0";
     f_code := {["#0" := finish_call discard (Call (Val api)
       ((fun a => (use{a.2} (Var a.1))%E) <$> params))]} |}.

Definition forwarder := direct_client false.
Definition void_forwarder := direct_client true.

Definition forwards (params : list parameter) (api : loc) :=
  forall (ls : list loc), length ls = length params ->
    subst_l (zip (stack_arg <$> params).*1 (val_of_loc <$> ls))
      (Call (Val api) ((fun a => (use{a.2} (Var a.1))%E) <$> params)) =
    Call (Val api) (zip_with load_arg params ls).

Lemma pointer_arg p name : well_typed (val_of_loc p) (name, PtrOp).
Proof. split; [apply val_of_loc_n_length | apply mem_cast_id_loc]. Qed.
Lemma integer_arg v it n name :
  val_to_Z v it = Some n -> well_typed v (name, IntOp it).
Proof.
  intros H. split; [exact (val_to_Z_length _ _ _ H) | exact (mem_cast_id_int _ _ _ H)].
Qed.

Section Forward.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_load_args (api : loc) params ls vs prev Φ :
    Forall2 has_layout_loc ls (stack_arg <$> params).*2 ->
    Forall2 well_typed vs params ->
    ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
    (([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
      WP Call (Val api) (Val <$> (prev ++ vs)) {{ Φ }}) -∗
    foldr (λ e f, (λ vl, WP e {{ v, f (vl ++ [v]) }}))
      (λ vl, WP Call (Val api) (Val <$> vl) {{ Φ }}) (zip_with load_arg params ls) prev.
  Proof.
    revert vs ls prev. induction params as [|a params IH]; intros vs ls prev Hls Hvs.
    - inversion Hls; inversion Hvs; subst. simpl. rewrite app_nil_r.
      iIntros "Hl H". by iApply "H".
    - inversion Hls as [|l ? tail ? Hl Htail]; subst.
      inversion Hvs as [|v ? rest ? Hv Hrest]; subst. destruct Hv as [Hv Hcast].
      simpl. iIntros "[Hl Hargs] H".
      iApply (wp_deref with "Hl"); [by right | apply val_to_of_loc | exact Hl | exact Hv |].
      iNext. iIntros (st) "Hl". rewrite Hcast.
      iApply (IH rest tail (prev ++ [v]) Htail Hrest with "Hargs").
      iIntros "Hargs". rewrite -app_assoc /=. iApply "H". by iFrame.
  Qed.

  (* Keep argument slots until the client has made its final call.
     In particular a retry must reload the same cursor or integer. *)
  Lemma wp_load_call (api : loc) params ls vs Φ :
    Forall2 has_layout_loc ls (stack_arg <$> params).*2 ->
    Forall2 well_typed vs params ->
    ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
    (([∗ list] l; v ∈ ls; vs, l ↦ v) -∗ WP Call (Val api) (Val <$> vs) {{ Φ }}) -∗
    WP Call (Val api) (zip_with load_arg params ls) {{ Φ }}.
  Proof.
    iIntros (Hls Hvs) "Hls H".
    iApply wp_call_bind. iApply @wp_value. by iApply (wp_load_args api params ls vs [] _ Hls Hvs with "Hls H").
  Qed.

  Lemma forget_args params ls vs :
    Forall2 has_layout_loc ls (stack_arg <$> params).*2 ->
    Forall2 well_typed vs params ->
    ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
    ([∗ list] l; a ∈ ls; (stack_arg <$> params), l ↦|a.2|).
  Proof.
    intros Hls Hvs. revert ls Hls. induction Hvs as [|v a vs params [Hv _] Hvs IH].
    - intros ls Hls. inversion Hls; subst. iIntros "_". done.
    - intros ls Hls. inversion Hls as [|l ? rest ? Hl Hrest]; subst. simpl.
      iIntros "[Hl H]". iSplitL "Hl"; first by iExists v; iFrame.
      by iApply (IH rest Hrest).
  Qed.

  Local Lemma finish_subst discard env e :
    subst_stmt env (finish_call discard e) = finish_call discard (subst_l env e).
  Proof.
    have Hv : subst_l env (Val VOID) = Val VOID by induction env as [|[x v] xs IH]; done.
    destruct discard; rewrite /finish_call /subst_stmt /=; by rewrite ?Hv.
  Qed.

  Local Lemma wps_finish (discard : bool) (e : expr) blocks Φ :
    WP e {{ v, Φ (if discard then VOID else v) }} -∗
    WPs finish_call discard e {{ blocks, Φ }}.
  Proof.
    iIntros "H". destruct discard; simpl; wps_bind;
      iApply (wp_wand with "H"); iIntros (v) "Hv".
    - iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return. done.
    - iApply wps_return. done.
  Qed.

  Local Lemma wp_direct discard params client api vs Φ :
    forwards params api -> Forall2 well_typed vs params ->
    fntbl_entry client (direct_client discard params api) -∗
    WP Call (Val api) (Val <$> vs) {{ v, Φ (if discard then VOID else v) }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros (Hsubst Hvs) "Hfn Hapi".
    iApply (wp_call (val_of_loc client) vs with "Hfn").
    - apply val_to_of_loc.
    - clear Hsubst. induction Hvs as [|v a vs params [Hv _] _ IH]; constructor; done.
    - iNext. iIntros (ls locals Hls) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      have Hlen := Forall2_length _ _ _ Hls.
      simpl in Hlen. rewrite !length_fmap in Hlen.
      iExists (λ v, (([∗ list] l; a ∈ ls; (stack_arg <$> params), l ↦|a.2|) ∗ Φ v)%I).
      iSplitL "Hargs Hapi".
      + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
        iNext. simpl. rewrite !app_nil_r finish_subst (Hsubst ls Hlen).
        iApply wps_finish. iApply (wp_load_call api params ls vs _ Hls Hvs with "Hargs").
        iIntros "Hslots". iApply (wp_wand with "Hapi"). iIntros (v) "Hv".
        iFrame "Hv". by iApply (forget_args _ _ _ Hls Hvs with "Hslots").
      + iIntros (v) "[Hslots Hv]". simpl. by iFrame.
  Qed.
  Lemma wp_forward params client api vs Φ :
    forwards params api -> Forall2 well_typed vs params ->
    fntbl_entry client (forwarder params api) -∗
    WP Call (Val api) (Val <$> vs) {{ Φ }} -∗ WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof. apply (wp_direct false). Qed.

  Lemma wp_forward_void params client api vs (P : iProp Σ) :
    forwards params api -> Forall2 well_typed vs params ->
    fntbl_entry client (void_forwarder params api) -∗
    WP Call (Val api) (Val <$> vs) {{ _, P }} -∗ WP Call (Val client) (Val <$> vs) {{ _, P }}.
  Proof. apply (wp_direct true params client api vs (λ _, P)). Qed.
End Forward.

(* Unroll just the argument list. Rocq checks the name substitutions,
   including that a wrapper really forwards each argument in order. *)
Ltac check_forwarder :=
  unfold forwards; intros ls Hlen;
  repeat match goal with
  | H : length ?xs = _ |- _ => is_var xs; destruct xs; simpl in H; try discriminate
  | H : S _ = S _ |- _ => injection H; clear H; intros H
  end; reflexivity.

Ltac check_arguments :=
  repeat (constructor; [apply pointer_arg || (eapply integer_arg; eassumption)|]); done.

(* Every reducible call to a function table entry has the same arity.
   The argument-layout condition holds even for stack allocation failure. *)
Lemma call_arity (vf : val) (vs : list val) σ a fn events next after threads :
  val_to_loc vf = Some (fn_loc a) ->
  σ.(st_fntbl) !! a = Some fn ->
  expr_step (Call (Val vf) (Val <$> vs)) σ events next after threads ->
  length vs = length fn.(f_args).
Proof.
  intros Haddr Hfn Hstep. inv_expr_step.
  all: match goal with
  | H : Forall2 has_layout_val _ _ |- _ =>
      apply Forall2_length in H; rewrite length_fmap in H; done
  end.
Qed.
