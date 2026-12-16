From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward StackArgs.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* No local variables. The control-flow graph is checked after
   substituting arbitrary stack slots of the right arity. *)
Definition parameter_frame (params : list parameter) (fn : function)
    (body : list loc -> gmap label stmt) :=
  f_args fn = (stack_arg <$> params) /\ f_local_vars fn = [] /\ f_init fn = "#0" /\
  ∀ (ls : list loc), length ls = length params ->
    (subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1)
      (val_of_loc <$> (ls ++ []))) <$> f_code fn) = body ls.

Ltac check_parameters :=
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  intros ls Hlen;
  repeat match goal with
  | H : length ?xs = _ |- _ => is_var xs; destruct xs; simpl in H; try discriminate
  | H : S _ = S _ |- _ => injection H; clear H; intros H
  end; reflexivity.

Section Parameters.
  Context `{!refinedcG Σ}.

  Lemma wp_parameters params fn body client vs (Φ : val -> iProp Σ) :
    parameter_frame params fn body -> Forall2 well_typed vs params ->
    fntbl_entry client fn -∗
    (∀ ls, ⌜Forall2 has_layout_loc ls (stack_arg <$> params).*2⌝ -∗
      ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
      WPs Goto "#0" {{ body ls, λ r,
        ([∗ list] l; p ∈ ls; (stack_arg <$> params), l ↦|p.2|) ∗ Φ r }}) -∗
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
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      iExists (λ r, (([∗ list] l; a ∈ ls; (stack_arg <$> params), l ↦|a.2|) ∗ Φ r)%I).
      iSplitL; last first.
      { iIntros (r) "[Hls Hr]". rewrite Ha Hlocal. simpl. by iFrame. }
      rewrite Hinit (Hbody ls Hlen). by iApply ("H" with "[] Hargs").
  Qed.

  Lemma wp_pointer_parameter params ls vs (i : nat) name p (Φ : val -> iProp Σ) :
    Forall2 has_layout_loc ls (stack_arg <$> params).*2 ->
    params !! i = Some (name, PtrOp) -> vs !! i = Some (val_of_loc p) ->
    ([∗ list] l; v ∈ ls; vs, l ↦ v) -∗
    (([∗ list] l; v ∈ ls; vs, l ↦ v) -∗ Φ (val_of_loc p)) -∗
    WP (use{PtrOp} (Val (default NULL_loc (ls !! i))))%E {{ Φ }}.
  Proof.
    iIntros (Hl Hn Hv) "Hargs H".
    destruct (pointer_at _ _ _ _ Hl Hn) as (a & Ha & Hly).
    rewrite Ha /=.
    iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Ha Hv with "Hargs") as "[Ha Hback]".
    iApply (wp_ptr_local _ _ _ Hly with "Ha"). iIntros "Ha".
    by iApply ("H" with "[Ha Hback]"); iApply "Hback".
  Qed.
End Parameters.
