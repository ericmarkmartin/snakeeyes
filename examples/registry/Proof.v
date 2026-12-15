From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result CodecRegistry.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Branch CString Reference Status CodecRegistry.
From SnakeEyes.Examples.Registry Require Import Code.

Definition change_client op :=
  match op with Register => impl_client_register | Unregister => impl_client_unregister end.
Definition item_client dir :=
  match dir with Encode => impl_client_encoder | Decode => impl_client_decoder end.
Definition incremental_client dir :=
  match dir with Encode => impl_client_incremental_encoder | Decode => impl_client_incremental_decoder end.
Definition stream_client dir :=
  match dir with Encode => impl_client_writer | Decode => impl_client_reader end.
Definition conversion_client dir :=
  match dir with Encode => impl_client_encode | Decode => impl_client_decode end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : registry_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_change op client api :
    fntbl_entry client (change_client op api) -∗ change_spec model runtime receiver op api -∗
    change_spec model runtime receiver op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p f w) "Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_probe client api :
    fntbl_entry client (impl_client_known api) -∗ known_spec model runtime api -∗
    known_spec model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_item dir client api :
    fntbl_entry client (item_client dir api) -∗ item_spec model runtime owned_ref dir api -∗
    item_spec model runtime owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w) "Hp Hw".
    destruct dir; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_lookup client api :
    fntbl_entry client (impl_client_lookup_error api) -∗ lookup_spec model runtime owned_ref api -∗
    lookup_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_register_error client api :
    fntbl_entry client (impl_client_register_error api) -∗ register_spec model runtime receiver api -∗
    register_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] args w) "Ha Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_incremental dir client api :
    fntbl_entry client (incremental_client dir api) -∗
    make_incremental_spec model runtime owned_ref dir api -∗
    make_incremental_spec model runtime owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] args w) "Ha Hw".
    destruct dir; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_stream dir client api :
    fntbl_entry client (stream_client dir api) -∗
    make_stream_spec model runtime receiver owned_ref dir api -∗
    make_stream_spec model runtime receiver owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p q] r] args w) "Ha Hw".
    have Hbody : stream_client dir api = impl_client_reader api by destruct dir; done.
    rewrite Hbody. iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_convert dir client api :
    fntbl_entry client (conversion_client dir api) -∗
    conversion_spec model runtime receiver owned_ref dir api -∗
    conversion_spec model runtime receiver owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p q] r] args w) "Ha Hw".
    have Hbody : conversion_client dir api = impl_client_decode api by destruct dir; done.
    rewrite Hbody. iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Ha Hw").
  Qed.

  Corollary wp_unknown client api p name w :
    fntbl_entry client (impl_client_known api) -∗ known_spec model runtime api -∗
    cstring p name -∗ runtime w None -∗ WP call_ptr client p {{ v, cstring p name ∗
      ∃ b after, ⌜val_to_Z v i32 = Some (bool_code b)⌝ ∗ runtime after None ∗
      ⌜b = false → ∃ e mid, Runtime.CodecRegistry.lookup model name w (Raised e) mid /\ clear_error model e mid after⌝ }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_probe with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_known with "Hclient Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (b after Hv Hknown) "Hw". iExists b, after. iFrame.
    iSplit; first done. iPureIntro. intros ->. by apply known_false.
  Qed.

  Definition install_action name f w out after :=
    exists status mid, register_error model name f w status mid /\
      match status with
      | Returned _ => lookup_error model (Some name) mid out after
      | Raised e => out = Raised e /\ after = mid
      end.

  Definition install_post p q name f w v : iProp Σ :=
    (cstring p name ∗ receiver q f ∗ object_post runtime owned_ref (install_action name f w) v)%I.

  Lemma wp_install client get put p q name f w :
    fntbl_entry client (impl_client_install get put) -∗
    register_spec model runtime receiver put -∗ lookup_spec model runtime owned_ref get -∗
    cstring p name -∗ receiver q f -∗ runtime w None -∗
    WP call_pair client p q {{ install_post p q name f w }}.
  Proof.
    iIntros "Hfn #Hput #Hget Hp Hq Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1 as [|b ? t2 ? Hb H2]; subst.
      inversion H2; subst. simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ install_post p q name f w v)%I).
      iSplitL "Ha Hb Hp Hq Hw"; last first.
      { iIntros (v) "(Ha & Hb & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha");
        [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb");
        [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
      iNext. iIntros (st2) "Hb". rewrite mem_cast_id_loc.
      iPoseProof ("Hput" $! (p,q) (name,f) w with "[Hp Hq] Hw") as "Hcall"; first by iFrame.
      iApply (wp_wand with "Hcall"). iIntros (status) "H".
      iDestruct "H" as (out Hcode mid Hput) "((Hp & Hq) & Hw)".
      iApply (wp_int_eq _ _ _ (status_number out) 0); [done|apply (i2v_bool_Some false)|].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      iAssert (b ↦|void*|)%I with "[Hb]" as "Hb".
      { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
      destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Ha");
          [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st3) "Ha". rewrite mem_cast_id_loc.
        iPoseProof ("Hget" $! p (Some name) mid with "Hp Hw") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "H".
        iDestruct "H" as (result) "[Href Hpost]".
        iDestruct "Hpost" as (after Hget) "[Hp Hw]".
        iApply wps_return. iSplitL "Ha".
        { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
        iFrame "Hb Hp Hq". iExists result, after. iSplit.
        { iPureIntro. exists (Returned tt), mid. done. }
        destruct result; by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iSplitL "Ha".
        { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
        iFrame "Hb Hp Hq". iExists (Raised e), mid. iSplit.
        { iPureIntro. exists (Raised e), mid. done. }
        iFrame. eauto using val_to_of_loc.
  Qed.

  Corollary wp_install_fresh client get put p q name f w :
    handlers model w name = None ->
    fntbl_entry client (impl_client_install get put) -∗
    register_spec model runtime receiver put -∗ lookup_spec model runtime owned_ref get -∗
    cstring p name -∗ receiver q f -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring p name ∗ receiver q f ∗
      object_post runtime owned_ref (λ out _, match out with
        | Returned result => result = f | Raised _ => True%type end) v }}.
  Proof.
    iIntros (Hfresh) "Hfn Hput Hget Hp Hq Hw".
    iPoseProof (wp_install client get put p q name f w with "Hfn Hput Hget Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Haction) "Hout".
    iExists out, after. iFrame. iPureIntro. destruct out as [result|err]; last done.
    destruct Haction as [[[]|e] [mid [Hput Hget]]]; last by destruct Hget as [H _].
    exact (proj1 (fresh_handler _ _ _ _ _ _ _ Hfresh Hput Hget)).
  Qed.
End Clients.
