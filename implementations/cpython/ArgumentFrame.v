From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward.

Local Open Scope string_scope.

Definition argument_blocks fn (ls : list loc) :=
  subst_stmt (zip (f_args fn).*1 (val_of_loc <$> ls)) <$> f_code fn.

(* These wrappers leave their parameter slots unchanged, even when they
   cast, insert or rearrange arguments for the next call. *)
Lemma wp_argument_frame `{!refinedcG Σ} params fn api vs (Φ : val -> iProp Σ) :
  f_args fn = stack_arg <$> params -> f_local_vars fn = [] ->
  Forall2 well_typed vs params ->
  fntbl_entry api fn -∗
  (∀ ls, ⌜Forall2 has_layout_loc ls (stack_arg <$> params).*2⌝ -∗
    ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
    WPs Goto (f_init fn) {{ argument_blocks fn ls,
      λ v, ([∗ list] l; arg ∈ ls; vs, l ↦ arg) ∗ Φ v }}) -∗
  WP Call (Val api) (Val <$> vs) {{ Φ }}.
Proof.
  iIntros (Hargs Hlocals Hvs) "Hfn Hbody".
  iApply (wp_call (val_of_loc api) vs with "Hfn").
  - apply val_to_of_loc.
  - rewrite Hargs. clear Hargs.
    induction Hvs as [|v a vs params [Hv _] _ IH]; constructor; done.
  - iNext. iIntros (ls locals Hls) "Hargs Hlocals". rewrite Hargs in Hls.
    iEval (rewrite Hlocals) in "Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    iExists (λ v, (([∗ list] l; a ∈ ls; vs, l ↦ a) ∗ Φ v)%I).
    iSplitL.
    + rewrite Hlocals !app_nil_r. by iApply ("Hbody" with "[] Hargs").
    + iIntros (v) "[Hargs Hpost]". rewrite Hargs Hlocals. iFrame "Hpost".
      iSplitL; last done. by iApply (forget_args _ _ _ Hls Hvs with "Hargs").
Qed.

Ltac enter_arguments :=
  let ls := fresh "ls" in let Hls := fresh "Hls" in
  iIntros (ls Hls) "Hargs"; cbn in Hls;
  repeat match goal with
    | H : Forall2 has_layout_loc _ (_ :: _) |- _ =>
        let arg := fresh "arg" in
        let rest := fresh "rest" in
        let Ha := fresh "Harg" in
        let Hr := fresh "Hrest" in
        inversion H as [|arg ? rest ? Ha Hr]; subst; clear H
    | H : Forall2 has_layout_loc _ [] |- _ => inversion H; subst; clear H
  end; simpl.
