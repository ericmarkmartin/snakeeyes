From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Weakrefs WeakCapture.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Binary Forward Branch Stack Reference Binding ObjectCall Weakrefs.
From SnakeEyes.Examples.Weakrefs Require Import Code.

Definition weak_client k :=
  match k with WeakRef => impl_client_weakref | Proxy => impl_client_proxy end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : weak_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_new k client api :
    fntbl_entry client (weak_client k api) -∗ weak_new_spec model runtime receiver owned_ref k api -∗
    weak_new_spec model runtime receiver owned_ref k client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q obj raw cb w Hcb) "Hp Hq Hw".
    destruct k; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_borrow client api :
    fntbl_entry client (impl_client_borrow api) -∗ weak_borrow_spec model runtime receiver live address api -∗
    weak_borrow_spec model runtime receiver live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p ref w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_get_ref client api :
    fntbl_entry client (impl_client_get_ref api) -∗ weak_get_spec model runtime receiver owned_ref api -∗
    weak_get_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p slot ref w) "Hp Hslot Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hslot Hw").
  Qed.

  Definition lock_post p ref w v : iProp Σ :=
    (receiver p ref ∗ ∃ out after, ⌜read_weak model AcquireTarget ref w out after⌝ ∗
      let '(obj, err) := encode_result id None out in
      optional_ref owned_ref obj v ∗ runtime after err)%I.

  Lemma wp_lock client get p ref w :
    fntbl_entry client (impl_client_lock get) -∗ weak_get_spec model runtime receiver owned_ref get -∗
    receiver p ref -∗ runtime w None -∗ WP call_ptr client p {{ lock_post p ref w }}.
  Proof.
    iIntros "Hfn #Hget Hp Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (slot rest ->) "[Hslot Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|arg ? tail ? Harg Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Harg _]".
      iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
      iExists (λ v, (arg ↦|void*| ∗ slot ↦|void*| ∗ lock_post p ref w v)%I).
      iSplitL "Harg Hslot Hp Hw"; last first.
      { iIntros (v) "(Harg & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Harg");
        [by right | apply val_to_of_loc | exact Harg | apply val_of_loc_n_length |].
      iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc. iApply @wp_value. simpl.
      iApply (wp_wand with "(Hget Hp Hslot Hw)"). iIntros (status) "[Hp Hpost]".
      iDestruct "Hpost" as (out after Hread Hstatus) "Hslot".
      iApply (wp_int_eq _ _ _ (optional_status out) 1); [done | apply (i2v_bool_Some true) |].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      iAssert (arg ↦|void*|)%I with "[Harg]" as "Harg".
      { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
      destruct out as [[obj|]|e]; simpl.
      + iDestruct "Hslot" as (ptr) "(Hslot & Howned & Hw)".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_deref with "Hslot");
          [by right | apply val_to_of_loc | exact Hslot | apply val_of_loc_n_length |].
        iNext. iIntros (st') "Hslot". rewrite mem_cast_id_loc. iApply wps_return.
        iFrame "Harg". iSplitL "Hslot".
        { iExists (val_of_loc ptr). iFrame. eauto using val_of_loc_n_length. }
        iFrame "Hp". iExists (Returned (Some obj)), after. by iFrame.
      + iDestruct "Hslot" as (ptr) "(Hslot & _ & Hw)".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Harg". iSplitL "Hslot".
        { iExists (val_of_loc ptr). iFrame. eauto using val_of_loc_n_length. }
        iFrame "Hp". iExists (Returned None), after. iFrame. eauto using val_to_of_loc.
      + iDestruct "Hslot" as "[Hslot Hw]".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Harg Hslot Hp".
        iExists (Raised e), after. iFrame. eauto using val_to_of_loc.
  Qed.

  Lemma wp_lock_created client get k obj cb initial ref w p :
    make_weak model k obj cb initial (Returned ref) w ->
    fntbl_entry client (impl_client_lock get) -∗ weak_get_spec model runtime receiver owned_ref get -∗
    receiver p ref -∗ runtime w None -∗ WP call_ptr client p
      {{ v, receiver p ref ∗ optional_ref owned_ref (Some obj) v ∗ runtime w None }}.
  Proof.
    iIntros (Hnew) "Hfn Hget Hp Hw".
    iPoseProof (wp_lock with "Hfn Hget Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out after Hread) "H".
    destruct (read_created _ _ _ _ _ _ _ _ _ _ Hnew Hread) as [-> ->]. done.
  Qed.

  Lemma wp_unobserved client api :
    fntbl_entry client (impl_client_unobserved api) -∗
    weak_new_spec model runtime receiver owned_ref WeakRef api -∗
    unobserved_spec model runtime receiver owned_ref WeakRef client.
  Proof.
    rewrite /unobserved_spec -object_call_equiv.
    iIntros "#Hfn #Hapi !>" (p obj w) "Hp Hw".
    iPoseProof ("Hapi" $! p NULL_loc obj None None w with "[] Hp [] Hw") as "Hcall".
    { iPureIntro. constructor. } { done. }
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hframe with "Harg"). iIntros "Harg". iApply @wp_value. simpl.
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & _ & Hr)". iApply wps_return.
    iFrame "Hp Hr". by iApply (forget_pointer with "Harg").
  Qed.

  Lemma wp_lock_spec client api :
    fntbl_entry client (impl_client_lock api) -∗
    weak_get_spec model runtime receiver owned_ref api -∗
    lock_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p ref w) "Hp Hw".
    iPoseProof (wp_lock client api p ref w with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "Hr". iExists out, after. iSplit; first done.
    destruct out; rewrite -optional_ref_equiv; done.
  Qed.

  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_weak_roundtrip client make lock drop create get p obj w :
    fntbl_entry client (impl_client_weak_roundtrip drop lock make) -∗
    fntbl_entry make (impl_client_unobserved create) -∗ fntbl_entry lock (impl_client_lock get) -∗
    weak_new_spec model runtime receiver owned_ref WeakRef create -∗
    weak_get_spec model runtime receiver owned_ref get -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗
      object_post runtime owned_ref (capture model release WeakRef obj w) v }}.
  Proof.
    iIntros "Hfn Hmake Hlock Hnew Hget Hdrop Hloan Hp Hw".
    iPoseProof (wp_unobserved with "Hmake Hnew") as "Hnew".
    iPoseProof (wp_lock_spec with "Hlock Hget") as "Hlock".
    iApply (wp_capture_calls model runtime receiver owned_ref release client make lock drop
      WeakRef p obj w with "Hfn Hnew Hlock Hdrop Hloan Hp Hw").
  Qed.

  Variable cleanup : cleanup_model W O E.
  Variable deallocating cleared : loc -> O -> iProp Σ.

  Lemma wp_clear client api :
    fntbl_entry client (impl_client_clear_weakrefs api) -∗
    weak_clear_spec runtime cleanup deallocating cleared api -∗
    weak_clear_spec runtime cleanup deallocating cleared client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p obj w err) "Hp Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hp Hw").
  Qed.
End Clients.
