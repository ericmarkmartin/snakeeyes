From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol IteratorObjects Send.
From SnakeEyes.Iris Require Import Contract Send.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Branch Reference ObjectCall Send.
From SnakeEyes.Examples.Send Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable constructors : iterator_model W O E.

  Lemma wp_seq_iter client api :
    fntbl_entry client (impl_client_seq_iter api) -∗
    seq_iter_spec runtime receiver owned_ref constructors api -∗
    seq_iter_spec runtime receiver owned_ref constructors client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_call_iter client api :
    fntbl_entry client (impl_client_call_iter api) -∗
    call_iter_spec runtime receiver owned_ref constructors api -∗
    call_iter_spec runtime receiver owned_ref constructors client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] xs w) "Hargs Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" $! (p,q) xs w with "Hargs Hw").
  Qed.

  Variable m : send_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_send client api :
    fntbl_entry client (impl_client_send api) -∗ send_spec runtime receiver owned_ref m api -∗
    send_spec runtime receiver owned_ref m client.
  Proof.
    rewrite !send_spec_equiv. iIntros "#Hfn #Hapi !>" (p q slot it x w) "Hp Hq Hw Hslot".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply ("Hapi" with "Hp Hq Hw Hslot").
  Qed.

  (* On completion transfer the result. On either other path the C
     client consumes the optional reference, preserving any exception.
     On an error the drop is a no-op because the output is NULL. *)
  Definition take_result (out : send_result O E) mid v : iProp Σ :=
    if bool_decide (send_status out = 0)
    then (optional_ref owned_ref (sent_item out) v ∗ runtime mid (pending_error out))%I
    else (⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ after,
      ⌜drop_effect release (sent_item out) (pending_error out) mid after⌝ ∗
      runtime after (pending_error out))%I.

  Definition take_post p q it x w v : iProp Σ :=
    (receiver p it ∗ receiver q x ∗ ∃ out mid,
      ⌜send_call m it x w out mid⌝ ∗ take_result out mid v)%I.

  Local Lemma stack_cell a p : has_layout_loc a void* -> a ↦ val_of_loc p -∗ a ↦|void*|.
  Proof. iIntros (Ha) "Hp". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. Qed.

  Lemma wp_take_return client send dec p q it x w :
    fntbl_entry client (impl_client_take_return send dec) -∗
    send_spec runtime receiver owned_ref m send -∗ decref_spec runtime owned_ref release dec -∗
    receiver p it -∗ receiver q x -∗ runtime w None -∗
    WP call_pair client p q {{ take_post p q it x w }}.
  Proof.
    rewrite send_spec_equiv. iIntros "Hfn #Hsend #Hdec Hp Hq Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (slot rest ->) "[Hslot Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? extra ? Hb Hextra]; subst.
      inversion Hextra; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ slot ↦|void*| ∗ take_post p q it x w v)%I).
      iSplitL "Ha Hb Hslot Hp Hq Hw"; last first.
      { iIntros (v) "(Ha & Hb & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha");
        [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb");
        [by right | apply val_to_of_loc | exact Hb | apply val_of_loc_n_length |].
      iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
      iApply @wp_value. simpl.
      iApply (wp_wand with "(Hsend Hp Hq Hw Hslot)"). iIntros (v) "(Hp & Hq & Hpost)".
      iDestruct "Hpost" as (out mid ptr Hcall Hz) "(Hslot & Hitem & Hw)".
      iApply (wp_int_eq _ _ _ (send_status out) 0); [done | apply (i2v_bool_Some false) |].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      iDestruct (stack_cell _ _ Ha with "Ha") as "Ha". iDestruct (stack_cell _ _ Hb with "Hb") as "Hb".
      destruct (bool_decide (send_status out = 0)) eqn:Hret; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_deref with "Hslot");
          [by right | apply val_to_of_loc | exact Hslot | apply val_of_loc_n_length |].
        iNext. iIntros (st'') "Hslot". rewrite mem_cast_id_loc.
        iApply wps_return. iDestruct (stack_cell _ _ Hslot with "Hslot") as "Hslot".
        iFrame "Ha Hb Hslot Hp Hq". iExists out, mid. rewrite /take_result Hret. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hslot");
          [by right | apply val_to_of_loc | exact Hslot | apply val_of_loc_n_length |].
        iNext. iIntros (st'') "Hslot". rewrite mem_cast_id_loc.
        iApply (wp_wand with "(Hdec Hitem Hw)"). iIntros (ignored) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
        iDestruct (stack_cell _ _ Hslot with "Hslot") as "Hslot".
        iFrame "Ha Hb Hslot Hp Hq". iExists out, mid. rewrite /take_result Hret.
        iFrame. eauto using val_to_of_loc.
  Qed.

  Lemma wp_take_stop_value client send dec p q it w e mid :
    has_send m w it = false ->
    supports CheckIterator (capabilities m w it) = true ->
    (forall raw final, advance m it w raw final -> raw = Raised e /\ final = mid) ->
    is_stop m e = true ->
    fntbl_entry client (impl_client_take_return send dec) -∗
    send_spec runtime receiver owned_ref m send -∗ decref_spec runtime owned_ref release dec -∗
    receiver p it -∗ receiver q (none_object m) -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p it ∗ receiver q (none_object m) ∗
      optional_ref owned_ref (Some (stop_value m e mid)) v ∗
      ∃ after, ⌜take_stop m e mid (stop_value m e mid) after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hslot Hiter Hadvance Hstop) "Hfn Hsend Hdec Hp Hq Hw".
    iPoseProof (wp_take_return with "Hfn Hsend Hdec Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "($ & $ & Hpost)". iDestruct "Hpost" as (out after Hcall) "Hout".
    destruct (send_return_value _ _ _ _ _ _ _ Hslot Hiter Hadvance Hstop Hcall) as [-> Htake].
    iDestruct "Hout" as "[$ Hw]". iExists after. by iFrame.
  Qed.
End Clients.
