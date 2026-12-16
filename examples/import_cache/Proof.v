From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ImportCache.
From SnakeEyes.CAPI Require Import Unary Nullary Stack Reference Exception AsciiConversion
  OptionalObject ImportCache.
From SnakeEyes.Examples.ImportCache Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable exception_type : W -> E -> loc.

  Lemma wp_table client api :
    fntbl_entry client (impl_client_table api) -∗
    table_api m runtime live address api -∗ table_api m runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w err) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    get_api m runtime receiver owned api -∗ get_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_add client api :
    fntbl_entry client (impl_client_add api) -∗
    add_api m runtime receiver live address api -∗ add_api m runtime receiver live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w _) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_add_bytes client api :
    fntbl_entry client (impl_client_add_bytes api) -∗
    bytes_api m runtime live address api -∗ bytes_api m runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p bytes w _) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_add_ref client api :
    fntbl_entry client (impl_client_add_ref api) -∗
    ref_api m runtime owned api -∗ ref_api m runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p bytes w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_get_or_add client get check add promote p x w :
    fntbl_entry client (impl_client_get_or_add check add get promote) -∗
    get_api m runtime receiver owned get -∗ occurred_spec runtime exception_type check -∗
    add_api m runtime receiver live address add -∗
    xnewref_spec runtime owned live address promote -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned (get_or_add m x w) v }}.
  Proof.
    iIntros "Hfn Hget Hcheck Hadd Hpromote Htest Hindicator Hp Hw".
    iPoseProof (wp_start m runtime receiver owned live address exception_type get check add
      promote p x w with "Hget Hcheck Hadd Hpromote Htest Hindicator Hp Hw") as "Hstart".
    iApply (wp_one_local "receiver" "hit" with "Hfn"); [done|done|done|].
    iIntros (a r Ha) "Ha Hr". iApply wps_goto.
    { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "Hstart"). iIntros (v) "H".
    iDestruct (pointer_choice with "H") as (obj Hv) "[Htest H]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hr"). iIntros (Hr) "Hr".
    wps_bind. iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|exact Hr|exact Hwidth|].
    iNext. iIntros (st) "Hr". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
    rewrite /local_blocks /local_post.
    iDestruct "H" as "[[%Hnz Hhit]|[-> Hcheck]]".
    - rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|exact Hr|exact Hwidth|].
      iNext. iIntros (st2) "Hr". rewrite Hcast. iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha". iSplitL "Hr". { iExists v. by iFrame. }
      rewrite Binding.object_post_equiv. done.
    - rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_wand with "Hcheck"). iIntros (flag) "H".
      iDestruct (pointer_choice with "H") as (err Herr) "[Htest H]".
      iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[%Hnz Hfailed]|[-> Hadd]]".
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iFrame "Ha". iSplitL "Hr". { iExists v. by iFrame. }
        rewrite Binding.object_post_equiv. done.
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iApply (wp_wand with "Hadd"). iIntros (b) "Hpromote".
        iApply (wp_wand with "Hpromote"). iIntros (z) "Hpost". iApply wps_return.
        iFrame "Ha". iSplitL "Hr". { iExists v. by iFrame. }
        rewrite Binding.object_post_equiv. done.
  Qed.
End Clients.


From SnakeEyes.Runtime Require Import Modules.
From SnakeEyes.CAPI Require Import Forward StackArgs OptionalCheck.

Section Status.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Local Notation release := (release_value (module_ops m)).

  Lemma wp_module_status client get drop probe p name w :
    fntbl_entry client (impl_client_module_status probe get drop) -∗
    get_api m runtime receiver owned get -∗
    decref_spec runtime owned release drop -∗ occurred_spec runtime exception_type probe -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    receiver p name -∗ runtime w None -∗
    WP call_ptr client p {{ checked_post runtime receiver release (get_module m) p name w }}.
  Proof.
    iIntros "Hfn Hget Hdrop Hprobe Htest Hind Hp Hw".
    iApply (wp_classify runtime receiver owned release (get_module m) exception_type
      (call_ptr get) [("receiver",PtrOp)] "hit" _ client get drop probe p [val_of_loc p] name w
      with "Hfn Hget Hdrop Hprobe Htest Hind Hp Hw"); [check_local|check_arguments|done].
  Qed.
End Status.

From SnakeEyes.CAPI Require Import Binary AddThenGet.

Section AddThenLookup.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable add read : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Theorem wp_add_then_get client make invoke drop p q bytes key w :
    fntbl_entry client (impl_client_add_then_get make invoke drop) -∗
    ref_api add runtime owned make -∗ get_api read runtime receiver owned invoke -∗
    decref_spec runtime owned (release_value (module_ops add)) drop -∗
    test_objects owned -∗ name p bytes -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p.1 q {{ post add read runtime receiver owned p q bytes key w }}.
  Proof.
    iIntros "Hfn Hadd Hget Hdrop Htest Hname Hkey Hw".
    iApply (wp_pair add read runtime receiver owned client make invoke drop p q bytes key w
      with "[Hfn Hadd Hget Hdrop Htest] Hname Hkey Hw").
    rewrite /services. by iFrame.
  Qed.
End AddThenLookup.
