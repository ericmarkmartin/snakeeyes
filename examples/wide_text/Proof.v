From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.Iris Require Import Contract WideText.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Forward Stack Ssize Reference WideText.
From SnakeEyes.Examples.WideText Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable token : loc -> nat -> iProp Σ.

  Lemma wp_ucs4 client api :
    fntbl_entry client (impl_client_ucs4 api) -∗
    ucs4_api model runtime receiver api -∗ ucs4_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p v f x s cap flag old w [Hv Hf] Hs) "Hh Hp Hw".
    iPoseProof ("Hapi" $! h p v f x s cap flag old w with "[] [//] Hh Hp Hw") as "Hcall";
      first by auto.
    unfold index_value in Hv. destruct Hf as [n [Hflag _]].
    iApply (wp_forward [("receiver", PtrOp); ("output", PtrOp); ("size", IntOp ssize_t);
      ("copy_null", IntOp i32)] client api [val_of_loc h; val_of_loc p; v; f]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_ucs4_copy client api :
    fntbl_entry client (impl_client_ucs4_copy api) -∗
    copy_api model runtime receiver token api -∗ copy_api model runtime receiver token client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h x s w Hs) "Hh Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hh Hw").
  Qed.

  Lemma wp_wide client api :
    fntbl_entry client (impl_client_wide api) -∗
    wide_api model runtime receiver api -∗ wide_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p v obj cap old w [Hv Hok]) "Hh Hp Hw".
    iPoseProof ("Hapi" $! h p v obj cap old w with "[] Hh Hp Hw") as "Hcall"; first by auto.
    unfold index_value in Hv.
    iApply (wp_forward [("receiver", PtrOp); ("output", PtrOp); ("size", IntOp ssize_t)]
      client api [val_of_loc h; val_of_loc p; v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_from_wide client api :
    fntbl_entry client (impl_client_from_wide api) -∗
    from_api model runtime owned_ref api -∗ from_api model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p v] [data n] w) "Hp Hw".
    iDestruct "Hp" as "[%Hok Hp]". destruct Hok as [Hv Hinput].
    iApply (wp_forward_int ssize_t _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" $! (p,v) (data,n) w with "[Hp] Hw"). by iFrame.
  Qed.

  Lemma wp_wide_copy client api :
    fntbl_entry client (impl_client_wide_copy api) -∗
    wide_copy_api model runtime receiver token api -∗ wide_copy_api model runtime receiver token client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p old x w) "Hh Hp Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hh Hp Hw").
  Qed.

  Local Lemma test_copy (out : api_result text E) v :
    copy_result (owned token) (λ r, val_to_loc r = Some NULL_loc) UCS4 v out -∗
    ∃ p, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      match out with
      | Returned data => ⌜p.2 ≠ 0⌝ ∗ owned token UCS4 v (terminated data)
      | Raised _ => ⌜p = NULL_loc⌝
      end.
  Proof.
    destruct out as [data|e].
    - iDestruct 1 as (p [Hv [Hnz Hp]]) "[Htoken Hbytes]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbound".
      iExists p. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      iSplit; first done. iExists p. by iFrame.
    - iIntros "%Hv". iExists NULL_loc. iSplit; first done.
      iSplit; [iApply wp_if_precond_null|done].
  Qed.

  Definition first_post h x w v : iProp Σ :=
    (receiver h x ∗ ∃ out after,
      ⌜copy model UCS4 (Some x) true w out after⌝ ∗ runtime after (pending_error out) ∗
      ⌜val_to_Z v u32 = Some (encode_result (hd 0) 4294967295 out).1⌝)%I.

  (* Read the first word, even when it is only the trailing zero. Rejoin
     the allocation before freeing it and never use its address afterward. *)
  Lemma wp_first client free api h x s w :
    string_view (strings model) w x s ->
    fntbl_entry client (impl_client_first free api) -∗ copy_api model runtime receiver token api -∗
    free_api token free -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ first_post h x w }}.
  Proof.
    iIntros (Hs) "Hfn #Hapi #Hfree Hh Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc h] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (p rest ->) "[Hp Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (f tail ->) "[Hf Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Ha _]".
      iExists (λ z, (a ↦|void*| ∗ p ↦|void*| ∗ f ↦|it_layout u32| ∗ first_post h x w z)%I).
      iSplitL "Ha Hp Hf Hh Hw"; last first.
      { iIntros (z) "(Ha & Hp & Hf & Hz)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof ("Hapi" $! h x s w with "[//] Hh Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[Hh H]".
      iDestruct "H" as (out after Hcopy) "[Howned Hw]".
      iDestruct (test_copy with "Howned") as (k Hv) "[Htest Howned]".
      have Hlayout_v : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hlayout_v with "Hp").
      iIntros (Hp) "Hp". wps_bind.
      iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|exact Hlayout_v|].
      iNext. iIntros (st1) "Hp". rewrite Hcast.
      iApply (wps_if_ptr with "Htest"); first done.
      destruct out as [data|e].
      + iDestruct "Howned" as "[%Hnz Howned]". rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. wp_bind.
        iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|exact Hlayout_v|].
        iNext. iIntros (st2) "Hp". rewrite Hcast.
        iDestruct (split_first with "Howned") as (q [Hq Halign]) "[Hword Hback]".
        destruct (copy_contents model UCS4 (Some x) true w data after Hcopy) as [y [_ [_ Hvalid]]].
        have Hchar : codepoint (hd 0 data).
        { destruct data; first by unfold codepoint; simpl; lia. by inversion Hvalid. }
        have Hvalue := ucs4_value _ Hchar.
        have Hwidth := val_to_Z_length _ _ _ Hvalue.
        iApply (wp_deref with "Hword"); [by right|exact Hq|exact Halign|exact Hwidth|].
        iNext. iIntros (st3) "Hword". rewrite (mem_cast_id_int _ _ _ Hvalue).
        iDestruct ("Hback" with "Hword") as "Howned".
        iApply (wps_store _ _ _ (IntOp u32) _ _ Hwidth with "Hf"). iIntros (Hf) "Hf".
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|exact Hlayout_v|].
        iNext. iIntros (st4) "Hp". rewrite Hcast.
        iApply (wp_wand with "(Hfree Howned)"). iIntros (ignored) "_".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_int_local _ _ _ _ _ Hf Hvalue with "Hf").
        iIntros "Hf". iApply wps_return. iFrame "Ha".
        iSplitL "Hp". { iExists v. by iFrame. }
        iSplitL "Hf". { iApply (forget_int _ _ _ _ Hf Hvalue with "Hf"). }
        iFrame "Hh". iExists (Returned data), after. by iFrame.
      + iDestruct "Howned" as %->. rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Ha Hf". iSplitL "Hp". { iExists v. by iFrame. }
        iFrame "Hh". iExists (Raised e), after. by iFrame.
  Qed.

  Corollary wp_first_value client free api h x s w :
    string_view (strings model) w x s ->
    fntbl_entry client (impl_client_first free api) -∗ copy_api model runtime receiver token api -∗
    free_api token free -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, receiver h x ∗ ∃ after err, runtime after err ∗
      ⌜val_to_Z v u32 = Some (match err with None => hd 0 s | Some _ => 4294967295 end)⌝ }}.
  Proof.
    iIntros (Hs) "Hfn Hapi Hfree Hh Hw".
    iPoseProof (wp_first client free api h x s w Hs with "Hfn Hapi Hfree Hh Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hcopy) "[Hw %Hret]".
    iExists after, (pending_error out). iFrame. iPureIntro. destruct out as [data|e]; last done.
    destruct (copy_contents _ _ _ _ _ _ _ Hcopy) as [y [Heq [Hy _]]].
    destruct Hs as [Hx _]. have -> : s = data by congruence. done.
  Qed.
End Clients.
