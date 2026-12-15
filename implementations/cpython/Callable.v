From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Protocol Branch.
From SnakeEyes.Examples.Protocol Require Import Proof.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthCode TruthOps.

Local Open Scope string_scope.

Section Callable.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable capabilities : W -> O -> capability -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* tp_call is observed without invoking it, including with a pending
     error. The accessor restores the receiver and the same runtime. *)
  Definition call_fields : iProp Σ :=
    (□ ∀ p o w err, receiver p o -∗ runtime w err -∗
      ∃ t (fn : option addr),
        ⌜capabilities w o CallSlot = (if fn is Some _ then true else false)⌝ ∗
        let field := ptr_field t struct__typeobject "tp_call" (default NULL_loc (fn_loc <$> fn)) in
        object_type p t ∗ field ∗
        (object_type p t -∗ field -∗ receiver p o ∗ runtime w err))%I.

  Lemma wp_PyCallable_Check api get_type :
    call_fields -∗ fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyCallable_Check get_type) -∗
    check_spec capabilities runtime receiver CheckCallable api.
  Proof.
    iIntros "#Hfields #Htype #Hfn !>" (p o w err) "Hp Hw".
    iDestruct ("Hfields" with "Hp Hw") as (t fn Hcap) "(Hobj & Hcall & Hclose)".
    iDestruct (field_bounds with "Hobj") as "#Hbounds".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ v, (a ↦|void*| ∗ check_post capabilities runtime receiver CheckCallable p o w err v)%I).
      iSplitL; last first.
      { iIntros (v) "[Ha Hpost]". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
      iPoseProof (read_local a p Ha) as "#Harg".
      iApply ("Harg" with "Ha"). iIntros "Ha". iApply (wp_test_nonnull with "Hbounds").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      do 2 (iApply wps_goto; [by rewrite lookup_fmap /=|iNext; rewrite /subst_stmt /subst_l /subst /=]).
      wps_bind.
      iApply Branch.wp_left_operand.
      iPoseProof (read_type_member "tp_call" get_type a p t
        (default NULL_loc (fn_loc <$> fn)) ltac:(by eexists) Ha with "Htype") as "#Hread".
      iApply ("Hread" with "[$Ha $Hobj $Hcall]"). iIntros "((Ha & Hobj) & Hcall)".
      iApply (wp_not_null with "[]").
      { destruct fn as [f|]; simpl; [by rewrite /wp_if_precond /fn_loc|iApply wp_if_precond_null]. }
      iApply wps_return. iSplitL "Ha".
      { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
      iSplitR; last by iApply ("Hclose" with "Hobj Hcall").
      iPureIntro. rewrite /supports Hcap i2v_bool_Some.
      destruct fn as [f|]; simpl.
      + rewrite bool_decide_true; [done|by discriminate].
      + rewrite bool_decide_false; [done|by intros H; apply H].
  Qed.

  Corollary wp_linked_callable client api get_type :
    call_fields -∗ fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry api (impl_PyCallable_Check get_type) -∗
    fntbl_entry client (check_client CheckCallable api) -∗
    check_spec capabilities runtime receiver CheckCallable client.
  Proof.
    iIntros "Hfields Htype Hfn #Hclient".
    iPoseProof (wp_PyCallable_Check with "Hfields Htype Hfn") as "#Htest".
    iIntros "!>" (p o w err) "Hp Hw".
    iApply (wp_protocol_client with "Hclient Htest Hp Hw").
  Qed.
End Callable.
