From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Branch Ternary Reference Status Stack StackPair IntBranch Construction.
From SnakeEyes.CAPI Require Import CancelBuild.
From SnakeEyes.Examples.Construction Require Import Code Cancel.
From SnakeEyes.Examples.Construction Require Export Setup.
Local Open Scope string_scope.

Definition creator kind :=
  match kind with ListPayload => impl_client_list_new | TuplePayload => impl_client_tuple_new end.
Definition setter kind :=
  match kind with ListPayload => impl_client_list_fill | TuplePayload => impl_client_tuple_fill end.
Definition make_one kind :=
  match kind with ListPayload => impl_client_list_one | TuplePayload => impl_client_tuple_one end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.

  Lemma wp_create kind client api :
    fntbl_entry client (creator kind api) -∗ create_spec model runtime building kind api -∗
    create_spec model runtime building kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n w Hv) "Hw".
    destruct kind; iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); try done;
      iApply ("Hapi" with "[] Hw"); done.
  Qed.

  Theorem wp_cancel_tuple reclaim client make new drop iv n w :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_tuple_cancel drop make) -∗
    fntbl_entry make (impl_client_tuple_new new) -∗
    create_spec model runtime building TuplePayload new -∗
    discard_vacant_spec reclaim runtime building TuplePayload drop -∗ runtime w None -∗
    WP Call (Val client) [Val iv] {{ cancel_result model reclaim runtime TuplePayload n w }}.
  Proof.
    iIntros (Hv) "Hfn Hmake Hnew Hdrop Hw".
    iApply (wp_cancel_calls _ _ _ _ _ _ Hv with "Hfn").
    iPoseProof (wp_create TuplePayload with "Hmake Hnew") as "Hmake".
    by iApply (wp_cancel_build _ _ _ _ _ _ _ _ _ _ Hv with "Hmake Hdrop Hw").
  Qed.

  Lemma wp_fill kind client api :
    fntbl_entry client (setter kind api) -∗ fill_spec model runtime owned_ref building kind api -∗
    fill_spec model runtime owned_ref building kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i q obj slots n item w Hi) "Hb Hq Hw".
    have Hbody : setter kind api = impl_client_tuple_fill api by destruct kind; done.
    rewrite Hbody. iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    iApply ("Hapi" with "[] Hb Hq Hw"); done.
  Qed.

  Lemma wp_shared client api :
    fntbl_entry client (impl_client_tuple_fill api) -∗
    shared_tuple_spec model runtime receiver owned_ref api -∗
    shared_tuple_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i q obj n item w Hi Hshared) "Hp Hq Hw".
    iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    iApply ("Hapi" $! p i q obj n item w with "[] [] Hp Hq Hw"); done.
  Qed.

  Definition one_post kind q item w v : iProp Σ :=
    (live_argument receiver q (Some item) ∗
      object_post runtime owned_ref (singleton_build model kind item w) v)%I.

  (* This continuation also lets an implementation supply just the
     path taken by a fresh private singleton, including physical fields. *)
  Definition one_calls make set retain q (Φ : val -> iProp Σ) :=
    (WP Call (Val make) [Val (i2v 1 ssize_t)] {{ v, ∃ p,
      ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ((⌜p = NULL_loc⌝ ∗ Φ v) ∨
       (⌜p.2 <> 0⌝ ∗ WP call_ptr retain q {{ u, ⌜val_to_loc u = Some q ∧ q.2 <> 0⌝ ∗
         WP call_three set p (i2v 0 ssize_t) q {{ status,
           ⌜val_to_Z status i32 = Some 0⌝ ∗ Φ v }} }})) }})%I.

  Lemma wp_one_from_calls kind client make set retain q Φ :
    fntbl_entry client (make_one kind make set retain) -∗
    one_calls make set retain q Φ -∗
    WP call_ptr client q {{ Φ }}.
  Proof.
    iIntros "Hfn H".
    have Hbody : make_one kind make set retain = impl_client_tuple_one make set retain
      by destruct kind; done.
    rewrite Hbody. iApply (wp_one_local "receiver" "result" with "Hfn"); [done|done|done|].
    iIntros (a slot Ha) "Ha Hslot". iApply wps_goto.
    { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value. simpl.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (p Hv) "[Htest H]".
    have Hlen : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Hslot"). iIntros (Hslot) "Hslot".
    wps_bind. iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|done|].
    iNext. iIntros (st) "Hslot". rewrite Hcast.
    iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[%Heq Hpost]|[%Hnz H]]".
    - subst p. rewrite bool_decide_false; last by intros H; apply H.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext]).
      rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|done|].
      iNext. iIntros (st') "Hslot". rewrite Hcast. iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iSplitL "Ha"; first done. iSplitL "Hslot"; last done. iExists v. by iFrame.
    - rewrite bool_decide_true; last by intros ->.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
      iApply @wp_value. simpl. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wp_wand with "H"). iIntros (u) "[%Hu H]".
      destruct Hu as [Hu Hq]. destruct (val_of_to_loc _ _ Hu) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (status) "[_ Hpost]".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
      iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
      iApply wps_return. iFrame "Ha Hslot". done.
  Qed.

  Lemma wp_one kind client make set retain q item w :
    fntbl_entry client (make_one kind make set retain) -∗
    create_spec model runtime building kind make -∗
    fill_spec model runtime owned_ref building kind set -∗
    newref_spec runtime receiver owned_ref retain -∗
    publish model runtime owned_ref building -∗
    live_argument receiver q (Some item) -∗ runtime w None -∗
    WP call_ptr client q {{ one_post kind q item w }}.
  Proof.
    iIntros "Hfn Hmake Hset Hretain Hpublish Hq Hw".
    iApply (wp_one_from_calls with "Hfn").
    by iApply (wp_one_start model runtime receiver owned_ref building kind make set retain
      q item w with "Hmake Hset Hretain Hpublish Hq Hw").
  Qed.
End Clients.

From SnakeEyes.CAPI Require Import Indexed.

Section Self.
  Context `{!refinedcG Σ}.

  Lemma wp_tuple_self_calls client retain fill p iv i (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some i ->
    fntbl_entry client (impl_client_tuple_self retain fill) -∗
    WP call_ptr retain p {{ v, ⌜val_to_loc v = Some p ∧ p.2 ≠ 0⌝ ∗
      WP call_three fill p iv p {{ Φ }} }} -∗
    WP call_index client p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hrun".
    iApply (wp_indexed i64 client p iv i
      (Return (Call (Val fill) [@{expr} use{PtrOp} ("receiver");
        use{IntOp i64} ("index"); Call (Val retain) [@{expr} use{PtrOp} ("receiver") ] ]))%E
      Φ Hi with "Hfn").
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hfill]".
    destruct Hv as [Hv Hnz]. destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply (wp_wand with "Hfill"). iIntros (u) "HΦ". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb". by iFrame.
  Qed.

  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  (* The API alone covers an already shared tuple. The concrete
     implementation proof also covers a previously unique receiver. *)
  Theorem wp_tuple_self client retain fill p iv i x w :
    val_to_Z iv i64 = Some i -> tuple_shared model w x ->
    fntbl_entry client (impl_client_tuple_self retain fill) -∗
    newref_spec runtime receiver owned retain -∗
    shared_tuple_spec model runtime receiver owned fill -∗
    live_argument receiver p (Some x) -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ∃ err after,
      ⌜reject_item model SharedTuple x w err after⌝ ∗
      int_result runtime status_code (Raised err) after v }}.
  Proof.
    iIntros (Hi Hshared) "Hfn #Hretain #Hfill Hp Hw".
    iApply (wp_tuple_self_calls _ _ _ _ _ _ _ Hi with "Hfn").
    iApply (wp_wand with "(Hretain Hp Hw)").
    iIntros (v) "(%Hv & [%Hnz Hp] & Hin & Hw)".
    iSplit; first done. destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    by iApply ("Hfill" $! p iv p x i x w with "[] [] Hp Hin Hw").
  Qed.
End Self.

Section Destructor.
  Context `{!refinedcG Σ}.

  (* The context cell remains a caller-owned output. The capsule's
     payload borrows its containing tuple, so obtaining that pointer
     does not invalidate the builder's count-one guard. *)
  Lemma wp_observer_calls client ctx payload get p cell x (Q : val -> iProp Σ) :
    fntbl_entry client (impl_client_tuple_observer ctx payload get) -∗
    cell ↦|void*| -∗
    WP call_ptr ctx p {{ c, ⌜c = val_of_loc cell⌝ ∗
      WP call_pair payload p NULL_loc {{ t, ⌜t = val_of_loc x⌝ ∗
        WP call_index get x (i2v 0 i64) {{ v, ⌜is_Some (val_to_loc v)⌝ ∗ Q v }} }} }} -∗
    WP call_ptr client p {{ _, ∃ v, cell ↦ v ∗ Q v }}.
  Proof.
    iIntros "Hfn Hcell Hcalls".
    iApply (wp_one_local "receiver" "cell" with "Hfn"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". rewrite /local_blocks /local_post.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (c) "[-> H]".
    iApply (wp_cast_loc _ _ cell); first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply @wp_value. simpl.
    iApply (wp_wand with "H"). iIntros (u) "[-> H]". iApply @wp_value. simpl.
    iApply (wp_wand with "H"). iIntros (v) "[%Hv HQ]".
    wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply (wps_store _ _ _ PtrOp with "Hcell"); first by apply val_to_loc_length.
    iIntros (_) "Hcell". iApply wps_return.
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm".
    iFrame "Ha Hm". iExists v. by iFrame.
  Qed.
End Destructor.

Section ObserveSetup.
  Context `{!refinedcG Σ}.
  Local Open Scope Z_scope.

  (* A failed allocation bypasses both writes to the tuple. On
     success the constructor supplies the resources for installation. *)
  Theorem wp_observed_fill client make setctx arm drop retain fill observer p q cell
      (R : loc -> iProp Σ) (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_observed_fill make setctx arm drop retain fill observer) -∗
    WP call_three make p (val_of_loc NULL_loc) NULL_loc {{ v,
      (⌜v = val_of_loc NULL_loc⌝ ∗ Φ (i2v (-1) i32)) ∨
      ∃ r, ⌜v = val_of_loc r ∧ r.2 ≠ 0⌝ ∗ loc_in_bounds r 0 ∗ R r }} -∗
    (∀ r, R r -∗ observe_install setctx arm retain fill observer p q cell r Φ) -∗
    WP call_three client p (val_of_loc q) cell {{ Φ }}.
  Proof.
    iIntros "Hclient Hmake Hnext". iApply (wp_setup_calls with "Hclient").
    iApply (wp_wand with "Hmake"). iIntros (v) "[[-> H]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. by iFrame.
    - iDestruct "H" as (r [-> Hnz]) "(#Hb & HR)".
      iExists r. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      iRight. iSplit; first done. by iApply "Hnext".
  Qed.
End ObserveSetup.

Section Witness.
  Context `{!refinedcG Σ}.
  Local Open Scope Z_scope.

  Local Ltac witness_jump :=
    iApply wps_goto; [by rewrite /pair_local_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Local Ltac witness_close Ha Hb Hm :=
    iApply wps_return;
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha";
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb";
    iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm"; by iFrame.

  (* The fill may reenter. On the error branch cleanup runs in its
     post-state, including the pending exception and private builder. *)
  Theorem wp_tuple_witness client make fill drop q cell (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_tuple_witness drop fill make) -∗
    WP Call (Val make) [Val (i2v 1 i64)] {{ v,
      (⌜v = val_of_loc NULL_loc⌝ ∗ Φ v) ∨
      ∃ p, ⌜v = val_of_loc p ∧ p.2 ≠ 0⌝ ∗ loc_in_bounds p 0 ∗
        WP call_three fill p (val_of_loc q) cell {{ status,
          (⌜status = i2v 0 i32⌝ ∗ Φ v) ∨
          (⌜status = i2v (-1) i32⌝ ∗ WP call_ptr drop p {{ _, Φ (val_of_loc NULL_loc) }}) }} }} -∗
    WP call_pair client q cell {{ Φ }}.
  Proof.
    iIntros "Hfn Hmake".
    iApply (wp_pair_local void* "value" "cell" "result" with "Hfn"); [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm". witness_jump. wps_bind.
    iApply (wp_wand with "Hmake"). iIntros (v) "[[-> H]|H]".
    - iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wps_if_ptr with "[]"); [apply val_to_of_loc|iApply wp_if_precond_null|].
      rewrite bool_decide_false; last by intros H; apply H. witness_jump. witness_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". witness_close Ha Hb Hm.
    - iDestruct "H" as (p [-> Hnz]) "[#Hp Hfill]".
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wps_if_ptr with "[]"); [apply val_to_of_loc|by iApply wp_if_precond_alloc|].
      rewrite bool_decide_true; last by intros ->. witness_jump. wps_bind.
      iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hfill"). iIntros (r) "[[-> H]|[-> H]]".
      + iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. witness_jump. witness_jump.
        wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". witness_close Ha Hb Hm.
      + iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. witness_jump. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
        iApply (wp_wand with "H"). iIntros (u) "H".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext. witness_close Ha Hb Hm.
  Qed.
End Witness.
