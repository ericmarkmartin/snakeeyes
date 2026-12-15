From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PendingCalls.
From SnakeEyes.Iris Require Import Contract PendingCalls.
From SnakeEyes.CAPI Require Import Unary Nullary Binary Stack Forward Binding Status ThreadLocks PendingCalls.
From SnakeEyes.Examples.PendingCalls Require Import Code.

Section Clients.
  Context {W Internal E : Type} `{!refinedcG Σ}.
  Variable model : pending_model W loc loc Internal E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ready : iProp Σ.
  Variable accepted completed : loc -> loc -> iProp Σ.
  Variable share held : loc -> Qp -> iProp Σ.
  Variable protected : iProp Σ.

  Lemma wp_add client api :
    fntbl_entry client (impl_client_add api) -∗
    add_pending_api model runtime ready accepted completed api -∗
    add_pending_api model runtime ready accepted completed client.
  Proof.
    iIntros "#Hfn #Hapi !>" (f a P) "Hready Hcb HP".
    iApply (wp_forward [("worker", PtrOp); ("payload", PtrOp)] client api
      [val_of_loc f; val_of_loc a] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! f a P with "Hready Hcb HP").
  Qed.

  Lemma wp_make client api :
    fntbl_entry client (impl_client_make api) -∗
    make_pending_api model runtime api -∗ make_pending_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w Hattached) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "[//] Hw").
  Qed.

  (* This callback runs with the main interpreter attached and a
     clear error indicator. Releasing a raw lock preserves both. *)
  Lemma wp_notify notify release h q :
    (forall w, callback_ready model w ->
       invoke_pending (public_calls model) (notify,h) w (Returned tt) w) ->
    fntbl_entry notify (impl_client_notify release) -∗
    release_api share held protected release -∗
    (share h q -∗ completed notify h) -∗
    callback_spec model runtime completed notify h (held h q ∗ protected)%I.
  Proof.
    iIntros (Hknown) "Hfn #Hrelease Hdone". iIntros (w Hactive) "[Hheld HP] Hw".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hrelease" $! h q with "Hheld HP") as "H".
    iApply (wp_wand with "H"). iIntros (u) "Hq".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha".
    iExists (Returned tt). iSplit; first (iPureIntro; apply (i2v_bool_Some false)).
    iExists w. iSplit.
    - iPureIntro. split; first done. split; [by apply Hknown|done].
    - iSplitL "Hdone Hq"; last done. iApply ("Hdone" with "Hq").
  Qed.

  Theorem wp_queue_or_release client release add notify h q :
    (forall w, callback_ready model w ->
       invoke_pending (public_calls model) (notify,h) w (Returned tt) w) ->
    fntbl_entry client (impl_client_queue_or_release release add notify) -∗
    fntbl_entry notify (impl_client_notify release) -∗
    add_pending_api model runtime ready accepted completed add -∗
    release_api share held protected release -∗
    (share h q -∗ completed notify h) -∗ ready -∗ held h q -∗ protected -∗
    WP call_ptr client h {{ v, ready ∗ ∃ ok, ⌜val_to_Z v i32 = Some (bool_code ok)⌝ ∗
      if ok then accepted notify h else share h q }}.
  Proof.
    iIntros (Hknown) "Hfn Hnotify #Hadd #Hrelease Hdone Hready Hheld HP".
    iPoseProof (wp_notify _ _ _ _ Hknown with "Hnotify Hrelease Hdone") as "Hcb".
    iPoseProof ("Hadd" $! notify h (held h q ∗ protected)%I
      with "Hready Hcb [$Hheld $HP]") as "Hcalls".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (v) "[Hready H]".
    iDestruct "H" as (ok Hv) "H". rewrite /enqueue_status in Hv.
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct ok; simpl.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha Hready". iExists true. iFrame. iPureIntro. apply (i2v_bool_Some true).
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct "H" as "[_ [Hheld HP]]".
      iPoseProof ("Hrelease" $! h q with "Hheld HP") as "H".
      iApply (wp_wand with "H"). iIntros (u) "Hq".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha Hready".
      iExists false. iFrame. iPureIntro. apply (i2v_bool_Some false).
  Qed.

  Theorem wp_submit_then_make client add make f a P w :
    attached model w ->
    fntbl_entry client (impl_client_submit_then_make add make) -∗
    add_pending_api model runtime ready accepted completed add -∗
    make_pending_api model runtime make -∗ ready -∗
    callback_spec model runtime completed f a P -∗ P -∗ runtime w None -∗
    WP call_pair client f a {{ submitted_post model runtime ready accepted completed f a P w }}.
  Proof.
    iIntros (Hattached) "Hfn Hadd Hmake Hready Hcb HP Hw".
    iPoseProof (wp_submit_make_calls model runtime ready accepted completed add make f a P w
      Hattached with "Hadd Hmake Hready Hcb HP Hw") as "Hcalls".
    iApply (wp_call (val_of_loc client) [val_of_loc f; val_of_loc a] with "Hfn").
    - apply val_to_of_loc.
    - repeat (constructor; [apply val_of_loc_n_length|]). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|p ? rest ? Hp Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Hp & Hb & _)".
      iExists (local_post p b (submitted_post model runtime ready accepted completed f a P w)).
      iSplitL "Hp Hb Hcalls"; last (iIntros (v) "(Hp & Hb & H)"; by iFrame).
      rewrite /local_post. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "Hcalls"). iIntros (v) "[Hready H]".
      iDestruct "H" as (ok Hv) "H". rewrite /enqueue_status in Hv.
      iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct ok; simpl.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        wps_bind. iDestruct "H" as "[Hsubmitted Hmake]".
        iApply (wp_wand with "Hmake"). iIntros (z) "H". iApply wps_return.
        iFrame "Hp Hb". iSplitL "Hready"; first done. iLeft. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
        iApply wps_return. iFrame "Hp Hb". iSplitL "Hready"; first done.
        iRight. iSplit; last done. iPureIntro. apply (i2v_bool_Some true).
  Qed.
End Clients.
