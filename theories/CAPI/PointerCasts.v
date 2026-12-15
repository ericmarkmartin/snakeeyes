From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* A projected variadic call may require explicit casts to match the
   type retrieved by va_arg. Preserve each cast in the generated code. *)
Definition formal := (var_name * bool)%type.
Definition layout_of (a : formal) := (a.1,void*).
Definition pass (a : formal) (e : expr) :=
  if a.2 then UnOp (CastOp PtrOp) PtrOp (use{PtrOp} e)%E else (use{PtrOp} e)%E.
Definition load a (l : loc) := pass a (Val l).

Definition wrapper (params : list formal) (api : loc) : function :=
  {| f_args := layout_of <$> params; f_local_vars := []; f_init := "#0";
     f_code := {["#0" := Return (Call (Val api)
       ((λ a, pass a (Var a.1)) <$> params))]} |}.

Definition passes (params : list formal) (api : loc) :=
  forall (ls : list loc), length ls = length params ->
    subst_l (zip (layout_of <$> params).*1 (val_of_loc <$> ls))
      (Call (Val api) ((λ a, pass a (Var a.1)) <$> params)) =
    Call (Val api) (zip_with load params ls).

Section Wrapper.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_pass a l p Φ :
    has_layout_loc l void* -> l ↦ val_of_loc p -∗
    (l ↦ val_of_loc p -∗ Φ (val_of_loc p)) -∗ WP load a l {{ Φ }}.
  Proof.
    iIntros (Hl) "Hl H". rewrite /load /pass. destruct a.2.
    - wp_bind. iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
      iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext. by iApply "H".
    - by iApply (wp_ptr_local _ _ _ Hl with "Hl H").
  Qed.

  Local Lemma wp_load (api : loc) params ls (ps : list loc) prev Φ :
    Forall2 has_layout_loc ls (layout_of <$> params).*2 -> length ps = length params ->
    ([∗ list] l; v ∈ ls; (val_of_loc <$> ps), l ↦ v) -∗
    (([∗ list] l; a ∈ ls; (layout_of <$> params), l ↦|a.2|) -∗
      WP Call (Val api) (Val <$> (prev ++ (val_of_loc <$> ps))) {{ Φ }}) -∗
    foldr (λ e f, (λ vl, WP e {{ v, f (vl ++ [v]) }}))
      (λ vl, WP Call (Val api) (Val <$> vl) {{ Φ }}) (zip_with load params ls) prev.
  Proof.
    revert ps ls prev. induction params as [|a params IH]; intros ps ls prev Hls Hps.
    - inversion Hls; subst. destruct ps; last done. simpl. rewrite app_nil_r.
      iIntros "_ H". iApply "H". done.
    - inversion Hls as [|l ? tail ? Hl Htail]; subst.
      destruct ps as [|p ps]; first done. injection Hps as Hps.
      cbn [zip_with foldr]. iIntros "[Hl Hargs] H".
      iApply (wp_pass _ _ _ _ Hl with "Hl"). iIntros "Hl".
      iPoseProof (forget_pointer _ _ Hl with "Hl") as "Hl".
      iApply (IH ps tail (prev ++ [val_of_loc p]) Htail Hps with "Hargs").
      iIntros "Hargs". rewrite -app_assoc /=. iApply "H". by iFrame.
  Qed.

  Local Lemma returning (e : expr) blocks Φ :
    WP e {{ Φ }} -∗ WPs Return e {{ blocks, Φ }}.
  Proof.
    iIntros "H". wps_bind. iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_return. done.
  Qed.

  Lemma wp_wrapper params client api (ps : list loc) Φ :
    passes params api -> length ps = length params ->
    fntbl_entry client (wrapper params api) -∗
    WP Call (Val api) (Val <$> (val_of_loc <$> ps)) {{ Φ }} -∗
    WP Call (Val client) (Val <$> (val_of_loc <$> ps)) {{ Φ }}.
  Proof.
    iIntros (Hsubst Hlen) "Hfn Hapi".
    iApply (wp_call (val_of_loc client) (val_of_loc <$> ps) with "Hfn").
    - apply val_to_of_loc.
    - clear Hsubst. revert ps Hlen. induction params; intros [|p ps] H; try done.
      constructor; [apply val_of_loc_n_length|]. apply IHparams. by injection H.
    - iNext. iIntros (ls locals Hls) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      have Hsize := Forall2_length _ _ _ Hls.
      simpl in Hsize. rewrite !length_fmap in Hsize.
      iExists (λ v, (([∗ list] l; a ∈ ls; (layout_of <$> params), l ↦|a.2|) ∗ Φ v)%I).
      iSplitL "Hargs Hapi".
      + iApply wps_goto. { rewrite lookup_fmap lookup_singleton. done. }
        iNext. simpl. rewrite !app_nil_r /subst_stmt /= (Hsubst ls Hsize).
        iApply returning. iApply wp_call_bind. iApply @wp_value.
        iApply (wp_load api params ls ps [] _ Hls Hlen with "Hargs").
        iIntros "Hslots". iApply (wp_wand with "Hapi"). iIntros (v) "Hv".
        by iFrame.
      + iIntros (v) "[Hslots Hv]". simpl. by iFrame.
  Qed.
End Wrapper.

Ltac check_wrapper :=
  unfold passes; intros ls Hlen;
  repeat match goal with
  | H : length ?xs = _ |- _ => is_var xs; destruct xs; simpl in H; try discriminate
  | H : S _ = S _ |- _ => injection H; clear H; intros H
  end; reflexivity.
