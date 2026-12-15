From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Capsules.
From SnakeEyes.Iris Require Import Contract Capsules.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Indexed Branch CString Reference Status Binding Capsules.
From SnakeEyes.Examples.Capsules Require Import Code.

Definition accessor_client which :=
  match which with
  | Name => impl_client_name
  | Context => impl_client_context
  | Destructor => impl_client_destructor
  end.

Definition update_client which :=
  match which with
  | Payload => impl_client_set_pointer
  | NameField => impl_client_set_name
  | ContextField => impl_client_set_context
  | DestructorField => impl_client_set_destructor
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : capsule_model W O loc E.
  Variable imports : import_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable foreign : capsule loc -> iProp Σ.

  Lemma wp_create client api :
    fntbl_entry client (impl_client_capsule api) -∗
    capsule_new_spec model runtime owned_ref foreign api -∗
    capsule_new_spec model runtime owned_ref foreign client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r ptr name d w Hp Hq Hr) "Hc Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" $! p q r ptr name d w with "[] [] [] Hc Hw"); done.
  Qed.

  Lemma wp_valid client api :
    fntbl_entry client (impl_client_capsule_valid api) -∗
    is_valid_spec model runtime receiver api -∗ is_valid_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p [q frac] obj name w err) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p (q,frac) obj name w err with "Hp Hq Hw").
  Qed.

  Lemma wp_pointer client api :
    fntbl_entry client (impl_client_pointer api) -∗
    get_pointer_spec model runtime receiver api -∗ get_pointer_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p [q frac]] arg w) "Ha Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! (p,(q,frac)) arg w with "Ha Hw").
  Qed.

  Lemma wp_field which client api :
    fntbl_entry client (accessor_client which api) -∗
    getter_spec model runtime receiver which api -∗ getter_spec model runtime receiver which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p obj w) "Hp Hw".
    destruct which; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_update which client api :
    fntbl_entry client (update_client which api) -∗
    setter_spec model runtime receiver foreign which api -∗
    setter_spec model runtime receiver foreign which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q obj patch w R Hwhich Hq) "Hp Hchange Hw".
    destruct which; iApply (wp_forward_pair with "Hfn");
      iApply ("Hapi" $! p q obj patch w R with "[] [] Hp Hchange Hw"); done.
  Qed.

  Corollary wp_rename client api p q obj w c name R :
    contents model w obj = Some c -> raw_arg q (fst <$> name) ->
    fntbl_entry client (impl_client_set_name api) -∗
    setter_spec model runtime receiver foreign NameField api -∗
    live_argument receiver p (Some obj) -∗ name_storage name -∗
    (foreign c ==∗ foreign (Capsule (pointer c) name (destructor c) (context c)) ∗ R) -∗
    runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      live_argument receiver p (Some obj) ∗ name_storage (Runtime.Capsules.label c) ∗ R ∗ ∃ after,
      ⌜contents model after obj =
        Some (Capsule (pointer c) name (destructor c) (context c))⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hc Hq) "Hfn Hapi Hp Hname Hforeign Hw".
    iPoseProof (wp_update NameField with "Hfn Hapi") as "Hclient".
    iPoseProof (exchange_name model foreign w (Some obj) c name R Hc
      with "Hname Hforeign") as "Hexchange".
    iPoseProof ("Hclient" $! p q (Some obj) (SetName name) w _ with
      "[] [] Hp Hexchange Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hcode) "($ & ($ & $) & H)".
    iDestruct "H" as (after Hupdate) "Hw".
    rewrite /update Hc in Hupdate. destruct Hupdate as (-> & _ & Hnext).
    iSplit; first done. iExists after. by iFrame.
  Qed.

  Lemma wp_import client api :
    fntbl_entry client (impl_client_capsule_import api) -∗
    capsule_import_spec runtime imports api -∗ capsule_import_spec runtime imports client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v flag Hv). iIntros "!>" (p path w) "Hp Hw".
    iApply (wp_forward_int i32 _ _ _ _ flag with "Hfn"); first done.
    iPoseProof ("Hapi" $! v flag with "[]") as "#Himport"; first done.
    iApply ("Himport" with "Hp Hw").
  Qed.

  Definition find_post p q frac obj name w v :=
    (⌜pointer_value v (Runtime.Capsules.find model w obj name)⌝ ∗ live_argument receiver p obj ∗
      optional_cstring_fraction (q,frac) name ∗ runtime w None)%I.

  (* Validation is total and leaves the world unchanged. In the matching
     branch no callback intervenes before the checked pointer lookup. *)
  Theorem wp_find client get test p q frac obj name w :
    fntbl_entry client (impl_client_find get test) -∗
    is_valid_spec model runtime receiver test -∗ get_pointer_spec model runtime receiver get -∗
    live_argument receiver p obj -∗ optional_cstring_fraction (q,frac) name -∗ runtime w None -∗
    WP call_pair client p q {{ find_post p q frac obj name w }}.
  Proof.
    iIntros "Hfn #Htest #Hget Hp Hq Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ find_post p q frac obj name w v)%I).
      iSplitL "Ha Hb Hp Hq Hw"; last first.
      { iIntros (v) "(Ha & Hb & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
      iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
      iPoseProof ("Htest" $! p (q,frac) obj name w None with "Hp Hq Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (status) "H".
      iDestruct "H" as (ok Hcode) "(-> & Hp & Hq & Hw)".
      iApply (wp_int_eq _ _ _ _ 1); [exact Hcode|apply (i2v_bool_Some true)|].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      destruct (Runtime.Capsules.valid model w obj name) eqn:Hv; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
        iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
        iNext. iIntros (st2) "Hb". rewrite mem_cast_id_loc.
        iPoseProof (wp_valid_pointer _ _ _ _ _ _ _ _ _ _ Hv with "Hget Hp Hq Hw") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "Hpost". iApply wps_return.
        iFrame "Hpost". iSplitL "Ha".
        { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
        iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iSplitL "Ha".
        { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
        iSplitL "Hb".
        { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
        rewrite /find_post (invalid_find _ _ _ _ Hv). iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Clients.
