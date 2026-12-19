From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack.

Local Open Scope list_scope.

Definition local_slot := (var_name * layout)%type.
Definition local_binding (f : var_name -> loc) x := (x, val_of_loc (f x)).

(* A generated block may have dozens of locals in frontend order.
   Name them using the actual stack addresses assigned by wp_call. *)
Lemma bind_locals (names : list var_name) (ls : list loc) :
  NoDup names -> length ls = length names ->
  ∃ f : var_name -> loc, ls = f <$> names.
Proof.
  induction names as [|x names IH] in ls |- *; destruct ls as [|a ls];
    intros Hdup Hlen; try discriminate.
  - by exists (λ _, NULL_loc).
  - apply NoDup_cons in Hdup as [Hfresh Hdup].
    destruct (IH ls Hdup ltac:(by injection Hlen)) as [f Hf].
    exists (λ y, if decide (x = y) then a else f y).
    rewrite Hf fmap_cons decide_True //; f_equal.
    apply list_fmap_ext. intros i y Hy. rewrite decide_False; first done.
    intros ->. apply Hfresh. by eapply list_elem_of_lookup_2.
Qed.

Lemma binding_zip (names : list var_name) (f : var_name -> loc) :
  zip names (val_of_loc <$> (f <$> names)) = local_binding f <$> names.
Proof.
  induction names as [|x names IH]; first done.
  by rewrite !fmap_cons /= IH.
Qed.

Definition named_blocks fn x y (a b : loc) (f : var_name -> loc) :=
  subst_stmt ((x, val_of_loc a) :: (y, val_of_loc b) ::
    (local_binding f <$> (f_local_vars fn).*1)) <$> f_code fn.

Section Locals.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (vars : list local_slot).

  Definition named_cells f vars :=
    ([∗ list] slot ∈ vars, f slot.1 ↦|slot.2|)%I.

  Lemma named_cells_order f vars :
    ([∗ list] l; v ∈ f <$> vars.*1; vars, l ↦|v.2|) ⊣⊢ named_cells f vars.
  Proof.
    rewrite /named_cells. induction vars as [|[x ly] vars IH]; first done.
    by rewrite !fmap_cons big_sepL2_cons big_sepL_cons IH.
  Qed.

  Lemma named_cells_permute f xs ys :
    xs ≡ₚ ys -> named_cells f xs ⊣⊢ named_cells f ys.
  Proof. by intros H; rewrite /named_cells H. Qed.

  Lemma wp_named_pair fn x y api p q (Φ : val -> iProp Σ) :
    f_args fn = [(x, void*); (y, void*)] -> NoDup (f_local_vars fn).*1 ->
    fntbl_entry api fn -∗
    (∀ a b f, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ named_cells f (f_local_vars fn) -∗
      WPs Goto (f_init fn) {{ named_blocks fn x y a b f,
        λ v, a ↦|void*| ∗ b ↦|void*| ∗ named_cells f (f_local_vars fn) ∗ Φ v }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hargs Hdup) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - rewrite Hargs. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      have [f ->] := bind_locals _ locals Hdup ltac:(by rewrite length_fmap).
      iDestruct "Hargs" as "(Ha & Hb & _)". iEval (rewrite named_cells_order) in "Hlocals".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ named_cells f (f_local_vars fn) ∗ Φ v)%I).
      iSplitL.
      + simpl. rewrite binding_zip. by iApply ("Hbody" with "[] [] Ha Hb Hlocals").
      + iIntros (v) "(Ha & Hb & Hlocals & Hpost)". rewrite named_cells_order. simpl. by iFrame.
  Qed.
End Locals.
