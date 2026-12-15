From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Unary Branch Reference Calls Iteration.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe IndexStrong PromoteCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Promote.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* The common return expression promotes either the receiver itself
     or the class just read from its header. *)
  Lemma wp_promote helper a x w (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> live w x -> (address w x).2 <> 0 ->
    retain_item runtime owned_ref live address helper -∗
    a ↦ val_of_loc (address w x) -∗ runtime w None -∗
    (a ↦ val_of_loc (address w x) -∗ owned_ref (address w x) x -∗ runtime w None -∗
      Φ (val_of_loc (address w x))) -∗
    WP Call (Val helper) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)) ]
      {{ Φ }}.
  Proof.
    iIntros (Ha Hlive Hnz) "#Hretain Ha Hw HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a (address w x) Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof ("Hretain" $! w x with "[] Hw") as "Hcall".
    { by iPureIntro; rewrite /borrowed val_to_of_loc. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Href & Hw)".
    by iApply ("HΦ" with "Ha Href Hw").
  Qed.

  Definition receiver_borrow : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      ⌜p = address w x /\ live w x /\ p.2 <> 0⌝)%I.

  Lemma wp_PyObject_SelfIter api helper :
    fntbl_entry api (impl_PyObject_SelfIter helper) -∗
    retain_item runtime owned_ref live address helper -∗ receiver_borrow -∗
    self_iter_spec runtime receiver owned_ref api.
  Proof.
    iIntros "#Hfn #Hretain #Hview !>" (p x w) "Hp Hw".
    iDestruct ("Hview" with "Hp Hw") as %(-> & Hlive & Hnz).
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_promote helper a x w _ Ha Hlive Hnz with "Hretain Ha Hw").
    iIntros "Ha Href Hw". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iFrame. by rewrite val_to_of_loc.
  Qed.

  Variable model : call_model W O E.

  Definition class_borrow : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      let t := actual_type model w x in
      let field := object_type p (address w t) in
      ⌜is_type model w t /\ live w t /\ (address w t).2 <> 0⌝ ∗
      field ∗ (field -∗ receiver p x ∗ runtime w None))%I.

  Lemma wp_PyObject_Type api get_type helper null_error :
    fntbl_entry api (impl_PyObject_Type get_type helper null_error) -∗
    fntbl_entry get_type impl_Py_TYPE -∗ retain_item runtime owned_ref live address helper -∗
    class_borrow -∗ type_spec model runtime receiver owned_ref api.
  Proof.
    iIntros "#Hfn #Htype #Hretain #Hview !>" (p x w) "Hp Hw".
    iDestruct ("Hview" with "Hp Hw") as "(%Hfacts & Hobj & Hclose)".
    destruct Hfacts as (Ht & Hlive & Hnz).
    iDestruct (field_bounds with "Hobj") as "#Hbounds".
    iApply (wp_one_local "o" "v" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha". iApply (wp_test_nonnull with "Hbounds").
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    do 2 (iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext;
      rewrite /subst_stmt /subst_l /subst /=]).
    wps_bind.
    set t := actual_type model w x.
    iPoseProof (read_receiver_type get_type a p (address w t) Ha with "Htype") as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iDestruct ("Hclose" with "Hobj") as "[Hp Hw]".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iApply (wp_promote helper tmp t w _ Htmp Hlive Hnz with "Hretain Htmp Hw").
    iIntros "Htmp Href Hw". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp").
    iFrame "Hw Hp". iSplit; first done. iExists (address w t). iFrame. by rewrite val_to_of_loc.
  Qed.
End Promote.
