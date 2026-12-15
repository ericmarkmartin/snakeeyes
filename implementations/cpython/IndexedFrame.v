From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Indexed Stack.
From SnakeEyes.CPython Require Import Fields.

Local Open Scope string_scope.

(* The sequence dispatchers and list slots take either a pointer or a
   count as their second argument. Keep the generated local list intact
   until specializing to a particular body. *)
Definition indexed_blocks fn arg idx (a b : loc) (locals : list loc) :=
  subst_stmt ((arg, val_of_loc a) :: (idx, val_of_loc b) ::
    zip (f_local_vars fn).*1 (val_of_loc <$> locals)) <$> f_code fn.

Ltac indexed_jump :=
  iApply wps_goto; [rewrite /indexed_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition indexed_locals fn (locals : list loc) :=
    ([∗ list] l; v ∈ locals; f_local_vars fn, l ↦|v.2|)%I.

  Lemma wp_two_arg_frame fn arg idx (ly : layout) api (p : loc) (iv : val) Φ :
    f_args fn = [(arg, void*); (idx, ly)] -> f_init fn = "#0" ->
    length iv = ly_size ly ->
    fntbl_entry api fn -∗
    (∀ a b locals, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b ly⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ iv -∗ indexed_locals fn locals -∗
      WPs Goto "#0" {{ indexed_blocks fn arg idx a b locals,
        λ v, a ↦|void*| ∗ b ↦|ly| ∗ indexed_locals fn locals ∗ Φ v }}) -∗
    WP Call (Val api) [Val p; Val iv] {{ Φ }}.
  Proof.
    iIntros (Hargs Hinit Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; [exact Hi|constructor].
    - rewrite Hargs Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|ly| ∗ indexed_locals fn locals ∗ Φ v)%I). iSplitL.
      + by iApply ("Hbody" $! a b locals with "[] [] Ha Hb Hlocals").
      + iIntros (v) "(Ha & Hb & Hlocals & HΦ)". simpl. by iFrame.
  Qed.

  Definition indexed_post fn a b locals (Φ : val -> iProp Σ) v :=
    (a ↦|void*| ∗ b ↦|it_layout i64| ∗ indexed_locals fn locals ∗ Φ v)%I.

  Lemma wp_indexed_frame fn arg idx api p iv i Φ :
    f_args fn = [(arg, void*); (idx, it_layout i64)] -> f_init fn = "#0" ->
    val_to_Z iv i64 = Some i ->
    fntbl_entry api fn -∗
    (∀ a b locals, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout i64)⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ iv -∗ indexed_locals fn locals -∗
      WPs Goto "#0" {{ indexed_blocks fn arg idx a b locals, indexed_post fn a b locals Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof. intros Hargs Hinit Hi. by apply wp_two_arg_frame, (val_to_Z_length _ _ _ Hi). Qed.

  Definition pair_post fn a b locals (Φ : val -> iProp Σ) v :=
    (a ↦|void*| ∗ b ↦|void*| ∗ indexed_locals fn locals ∗ Φ v)%I.

  Lemma wp_pair_frame fn arg idx api p q Φ :
    f_args fn = [(arg, void*); (idx, void*)] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a b locals, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ indexed_locals fn locals -∗
      WPs Goto "#0" {{ indexed_blocks fn arg idx a b locals, pair_post fn a b locals Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof. intros Hargs Hinit. apply wp_two_arg_frame; [done|done|apply val_of_loc_n_length]. Qed.
End Frame.
