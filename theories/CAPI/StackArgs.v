From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* Arbitrarily many typed parameters and one local with its own
   layout. The body proof works on a substituted control-flow graph. *)
Definition one_local (params : list parameter) local ly (fn : function)
    (body : list loc -> loc -> gmap label stmt) :=
  f_args fn = (stack_arg <$> params) /\ f_local_vars fn = [(local,ly)] /\
  f_init fn = "#0" /\
  ∀ (ls : list loc) (temp : loc), length ls = length params ->
    (subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1)
      (val_of_loc <$> (ls ++ [temp]))) <$> f_code fn) = body ls temp.

Ltac check_local :=
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  intros ls temp Hlen;
  repeat match goal with
  | H : length ?xs = _ |- _ => is_var xs; destruct xs; simpl in H; try discriminate
  | H : S _ = S _ |- _ => injection H; clear H; intros H
  end; reflexivity.

Lemma pointer_at params ls (i : nat) name :
  Forall2 has_layout_loc ls (stack_arg <$> params).*2 ->
  params !! i = Some (name,PtrOp) ->
  ∃ a, ls !! i = Some a /\ has_layout_loc a void*.
Proof.
  intros Hl Hi. apply (Forall2_lookup_r _ _ _ _ _ Hl).
  by rewrite !list_lookup_fmap Hi.
Qed.

Section Frame.
  Context `{!refinedcG Σ}.

  Lemma wp_args_local params local ly fn body (client : loc) vs (Φ : val -> iProp Σ) :
    one_local params local ly fn body -> Forall2 well_typed vs params ->
    fntbl_entry client fn -∗
    (∀ ls tmp, ⌜Forall2 has_layout_loc ls (stack_arg <$> params).*2⌝ -∗
      ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗ tmp ↦|ly| -∗
      WPs Goto "#0" {{ body ls tmp, λ r,
        ([∗ list] l; p ∈ ls; (stack_arg <$> params), l ↦|p.2|) ∗ tmp ↦|ly| ∗ Φ r }}) -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros ((Ha & Hlocal & Hinit & Hbody) Hvs) "Hfn H".
    iApply (wp_call (val_of_loc client) vs with "Hfn").
    - apply val_to_of_loc.
    - rewrite Ha. clear Ha Hbody.
      induction Hvs as [|v a vs params [Hv _] _ IH]; constructor; done.
    - iNext. iIntros (ls locals Hlayout) "Hargs Hlocals".
      rewrite Ha in Hlayout. have Hlen := Forall2_length _ _ _ Hlayout.
      rewrite !length_fmap in Hlen. iEval (rewrite Hlocal) in "Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hloc.
      destruct locals as [|tmp [|l ls']]; try discriminate.
      iDestruct "Hlocals" as "[Htmp _]".
      iExists (λ r, (([∗ list] l; p ∈ ls; (stack_arg <$> params), l ↦|p.2|) ∗
                     tmp ↦|ly| ∗ Φ r)%I).
      iSplitL; last first.
      { iIntros (r) "(Hls & Htmp & Hr)". rewrite Ha Hlocal. simpl. by iFrame. }
      rewrite Hinit (Hbody ls tmp Hlen). by iApply ("H" with "[] Hargs Htmp").
  Qed.
End Frame.
