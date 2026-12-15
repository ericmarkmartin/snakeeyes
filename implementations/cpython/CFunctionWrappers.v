From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef CFunctions.
From SnakeEyes.Iris Require Import CFunctions.
From SnakeEyes.CAPI Require Import Binary Stack Reference CFunctions.
From SnakeEyes.CPython Require Import TypeChecks CFunctionNewCode.

Local Open Scope string_scope.

Section Wrappers.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  Local Notation make := (create_api m runtime receiver owned N address code).

  Theorem wp_PyCFunction_New api extended :
    fntbl_entry api (impl_PyCFunction_New extended) -∗
    make WithModule extended -∗ make Basic api.
  Proof.
    iIntros "#Hapi #Hmake !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    destruct Hok as [[-> ->] _]. iDestruct "Hq" as %->. iDestruct "Hr" as %->.
    iPoseProof ("Hmake" $! dp p NULL_loc NULL_loc d self None None w
      with "[] Hd Hp [] [] Hw") as "Hcall"; [done|done|done|].
    iApply (wp_type_pair_named "ml" "self" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Hv". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Lemma wp_extended_call api method dp p q (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyCFunction_NewEx method) -∗
    WP creation_call WithClass method (dp,p,q,NULL_loc) {{ Φ }} -∗
    WP creation_call WithModule api (dp,p,q,NULL_loc) {{ Φ }}.
  Proof.
    iIntros "Hapi Hcall".
    iApply (wp_call (val_of_loc api) [val_of_loc dp;val_of_loc p;val_of_loc q] with "Hapi").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst. inversion H3; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v)%I).
      iSplitL.
      + iApply wps_goto; first by rewrite lookup_fmap /=.
        iNext. rewrite /subst_stmt /subst_l /subst /=.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc". iApply @wp_value.
        iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return.
        iFrame "Hv". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
        by iApply (forget_pointer with "Hc").
      + iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame.
  Qed.

  Theorem wp_PyCFunction_NewEx api method :
    fntbl_entry api (impl_PyCFunction_NewEx method) -∗
    make WithClass method -∗ make WithModule api.
  Proof.
    iIntros "#Hapi #Hmake !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    destruct Hok as [-> _]. iDestruct "Hr" as %->.
    iPoseProof ("Hmake" $! dp p q NULL_loc d self module None w
      with "[] Hd Hp Hq [] Hw") as "Hcall"; [done|done|].
    by iApply (wp_extended_call with "Hapi Hcall").
  Qed.
End Wrappers.
