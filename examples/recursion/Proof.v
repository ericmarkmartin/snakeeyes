From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Recursion.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import CString Unary Nullary Forward Stack Recursion.
From SnakeEyes.Examples.Recursion Require Import Code.

Section Calls.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : call_state W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable guard : Z -> iProp Σ.

  Lemma wp_get_limit client api :
    fntbl_entry client (impl_client_get_limit api) -∗ get_limit_api runtime api -∗
    get_limit_api runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s err) "Hs".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hs").
  Qed.

  Lemma wp_set_limit client api :
    fntbl_entry client (impl_client_set_limit api) -∗ set_limit_api runtime api -∗
    set_limit_api runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n s err [Hv Hdepth]) "Hs".
    iApply (wp_forward_void [("limit", IntOp i32)] client api [v] with "Hfn").
    - check_forwarder.
    - constructor; [by eapply integer_arg|constructor].
    - iApply ("Hapi" with "[] Hs"). done.
  Qed.

  Lemma wp_enter client api :
    fntbl_entry client (impl_client_enter api) -∗ enter_api runtime overflow guard api -∗
    enter_api runtime overflow guard client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] bytes s Hloc) "Hp Hs".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! (p,q) with "[] Hp Hs"). done.
  Qed.

  Lemma wp_leave client api :
    fntbl_entry client (impl_client_leave api) -∗ leave_api runtime guard api -∗
    leave_api runtime guard client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s err) "Hg Hs".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hg Hs").
  Qed.

  Theorem wp_call_guard client enter leave p q bytes s :
    location_string bytes ->
    fntbl_entry client (impl_client_call_guard enter leave) -∗
    enter_api runtime overflow guard enter -∗ leave_api runtime guard leave -∗
    cstring_fraction p q bytes -∗ runtime s None -∗
    WP call_ptr client p {{ guard_post runtime overflow p q bytes s }}.
  Proof.
    iIntros (Hloc) "Hfn #Henter #Hleave Hp Hs".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof ("Henter" $! (p,q) bytes s with "[] Hp Hs") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "[Hp H]". iDestruct "H" as (mid Henter) "[Hg Hs]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct out as [[]|e]; simpl.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply (wp_wand with "(Hleave Hg Hs)"). iIntros (r) "Hs".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iFrame "Ha Hp". iExists (Returned tt), (leave_call mid). iFrame.
      iPureIntro. split; first by exists mid. apply (i2v_bool_Some false).
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. iApply wps_return. iFrame "Ha Hp". iExists (Raised e), mid. iFrame.
      iPureIntro. split; first by exists mid. apply (i2v_bool_Some true).
  Qed.
End Calls.

Section Repr.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : repr_state W O -> option E -> iProp Σ.
  Variable ops : repr_ops W O E.
  Variable receiver : loc -> O -> iProp Σ.
  Variable guard : O -> bool -> iProp Σ.

  Lemma wp_repr_enter client api :
    fntbl_entry client (impl_client_repr_enter api) -∗ repr_enter_api runtime ops receiver guard api -∗
    repr_enter_api runtime ops receiver guard client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s) "Hp Hs".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hs").
  Qed.

  Lemma wp_repr_leave client api :
    fntbl_entry client (impl_client_repr_leave api) -∗ repr_leave_api runtime ops receiver guard api -∗
    repr_leave_api runtime ops receiver guard client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x recorded s err Hcan) "Hp Hg Hs".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "[] Hp Hg Hs"). done.
  Qed.

  Theorem wp_repr_guard client enter leave p x s :
    fntbl_entry client (impl_client_repr_guard enter leave) -∗
    repr_enter_api runtime ops receiver guard enter -∗
    repr_leave_api runtime ops receiver guard leave -∗
    receiver p x -∗ runtime s None -∗
    WP call_ptr client p {{ repr_guard_post runtime ops receiver p x s }}.
  Proof.
    iIntros "Hfn #Henter #Hleave Hp Hs".
    iApply (wp_one_local_layout (it_layout i32) "receiver" "status" with "Hfn"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". rewrite /local_blocks /frame_post.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Henter Hp Hs)"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "[Hp H]". iDestruct "H" as (mid Henter) "[Hg Hs]".
    iApply (wps_store _ _ _ (IntOp i32) _ _ (val_to_Z_length _ _ _ Hv) with "Hm").
    iIntros (Hm) "Hm". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct out as [[|b]|e]; simpl.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha Hm Hp". iExists (Returned AlreadyRendering), mid. iFrame.
      iPureIntro. split; first by exists mid. done.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof ("Hleave" with "[] Hp Hg Hs") as "H".
      { iPureIntro. by eapply begin_can_leave. }
      iApply (wp_wand with "H"). iIntros (r) "[Hp H]". iDestruct "H" as (after Hafter) "Hs".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha Hm Hp". iExists (Returned (BeginRendering b)), after. iFrame.
      iPureIntro. split; first by exists mid. apply (i2v_bool_Some false).
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha Hm Hp". iExists (Raised e), mid. iFrame.
      iPureIntro. split; first by exists mid. done.
  Qed.
End Repr.
