From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text TextTransform.
From SnakeEyes.CAPI Require Import Binary Indexed Ternary Forward Reference Text TextTransform.
From SnakeEyes.Examples.Transform Require Import Code.

Definition split_client dir :=
  match dir with FromLeft => impl_client_split | FromRight => impl_client_rsplit end.
Definition partition_client dir :=
  match dir with FromLeft => impl_client_partition | FromRight => impl_client_rpartition end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Let tm := text_ops model.

  Lemma wp_split dir client api :
    fntbl_entry client (split_client dir api) -∗ split_spec model runtime receiver owned_ref dir api -∗
    split_spec model runtime receiver owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i x y s sep limit w Hi Hsep) "Hp Hq Hw".
    have Hbody : split_client dir api = impl_client_split api by destruct dir; done.
    rewrite Hbody.
    iApply (wp_forward [("receiver", PtrOp); ("value", PtrOp); ("limit", IntOp ssize_t)]
      client api [val_of_loc p; val_of_loc q; i] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] [] Hp Hq Hw"); done.
  Qed.

  Lemma wp_partition dir client api :
    fntbl_entry client (partition_client dir api) -∗
    partition_spec model runtime receiver owned_ref dir api -∗
    partition_spec model runtime receiver owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y s sep w) "Hp Hq Hw".
    destruct dir; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_splitlines client api :
    fntbl_entry client (impl_client_splitlines api) -∗
    splitlines_spec model runtime receiver owned_ref api -∗
    splitlines_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i x s flag w Hi) "Hp Hw".
    iApply (wp_forward_int i32 _ _ _ _ flag with "Hfn"); first done.
    iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_replace client api :
    fntbl_entry client (impl_client_replace api) -∗ replace_spec model runtime receiver owned_ref api -∗
    replace_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r i x y z s old new limit w Hi) "Hp Hq Hr Hw".
    iApply (wp_forward [("receiver", PtrOp); ("old", PtrOp); ("replacement", PtrOp);
      ("limit", IntOp ssize_t)] client api [val_of_loc p; val_of_loc q; val_of_loc r; i]
      with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hq Hr Hw"); done.
  Qed.

  Lemma wp_join client api :
    fntbl_entry client (impl_client_join api) -∗ join_spec model runtime receiver owned_ref api -∗
    join_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y sep w Hsep) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_percent client api :
    fntbl_entry client (impl_client_format api) -∗ percent_spec model runtime receiver owned_ref api -∗
    percent_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x args s w) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_translate client api :
    fntbl_entry client (impl_client_translate api) -∗
    translate_spec model runtime receiver owned_ref api -∗
    translate_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r x table s errors w) "Hp Hq Hr Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Hp Hq Hr Hw").
  Qed.
  Variable release : O -> option E -> W -> W -> Prop.

  (* The caller can test and temporarily lend a strong reference. The
     loan has to be returned before the reference can be dropped. *)
  Definition lend : iProp Σ :=
    (□ ∀ p x, owned_ref p x -∗ wp_if_precond p ∗ receiver p x ∗
      (receiver p x -∗ owned_ref p x))%I.

  Local Lemma test_parts out w v :
    lend -∗ new_ref_result runtime owned_ref out w v -∗
    ∃ p, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗ runtime w (pending out) ∗
      match out with
      | Returned parts => ⌜p.2 ≠ 0⌝ ∗ receiver p parts ∗ (receiver p parts -∗ owned_ref p parts)
      | Raised _ => ⌜p = NULL_loc⌝
      end.
  Proof.
    iIntros "#Hlend Hout". destruct out as [parts|e].
    - iDestruct "Hout" as "[Href Hw]". iDestruct "Href" as (p [Hv Hnz]) "Howned".
      iDestruct ("Hlend" with "Howned") as "(Htest & Hp & Hback)".
      iExists p. simpl. by iFrame.
    - iDestruct "Hout" as "[%Hv Hw]". iExists NULL_loc.
      iSplit; first done. iSplitL ""; first iApply wp_if_precond_null. by iFrame.
  Qed.

  Local Definition returned_object (out : api_result O E) :=
    match out with Returned obj => Some obj | Raised _ => None end.

  Local Lemma result_parts out w v :
    new_ref_result runtime owned_ref out w v ⊣⊢
    optional_ref owned_ref (returned_object out) v ∗ runtime w (pending out).
  Proof. destruct out; done. Qed.

  Local Lemma ptr_layout v (p : loc) :
    val_to_loc v = Some p -> has_layout_val v void* /\ mem_cast_id v PtrOp.
  Proof.
    intros Hv. split; first by apply val_to_loc_length; eauto.
    by intros st; rewrite /mem_cast /= Hv.
  Qed.

  Local Lemma ref_layout obj v :
    optional_ref owned_ref obj v -∗ ⌜has_layout_val v void* /\ mem_cast_id v PtrOp⌝.
  Proof.
    destruct obj.
    - iIntros "H". iDestruct "H" as (p [Hv _]) "_". iPureIntro. eauto using ptr_layout.
    - iIntros "%Hv". iPureIntro. eauto using ptr_layout.
  Qed.

  Definition rejoin_action y sep limit s w out after :=
    exists first mid,
      split_call model FromLeft (Some y) (Some sep) limit s w first mid /\
      match first with
      | Raised e => out = Raised e /\ after = mid
      | Returned parts => exists built,
          join_call model (Some sep) parts mid out built /\
          release parts (pending out) built after
      end.

  Definition rejoin_post p q x y sep limit s w v : iProp Σ :=
    (receiver p x ∗ live_argument receiver q (Some y) ∗
      object_post runtime owned_ref (rejoin_action y sep limit s w) v)%I.

  Lemma wp_rejoin client join split dec p q i x y s sep limit w :
    val_to_Z i ssize_t = Some limit -> string_view tm w y sep ->
    fntbl_entry client (impl_client_rejoin join split dec) -∗
    split_spec model runtime receiver owned_ref FromLeft split -∗
    join_spec model runtime receiver owned_ref join -∗
    decref_spec runtime owned_ref release dec -∗ lend -∗
    text_arg tm receiver p w x s -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP Call (Val client) [Val p; Val q; Val i] {{ rejoin_post p q x y sep limit s w }}.
  Proof.
    iIntros (Hi Hsep) "Hfn #Hsplit #Hjoin #Hdec #Hlend Hp Hq Hw".
    have Hlen := val_to_Z_length _ _ _ Hi.
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q; i] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; first apply val_of_loc_n_length.
      constructor; [exact Hlen|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (res rest ->) "[Hres Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (slot tail ->) "[Hslot Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1 as [|b ? t2 ? Hb H2]; subst.
      inversion H2 as [|k ? t3 ? Hk H3]; subst. inversion H3; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hk & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
      iDestruct (heap_mapsto_layout_has_layout with "Hres") as %Hres.
      iExists (λ v, ((a ↦|void*| ∗ b ↦|void*| ∗ k ↦|it_layout ssize_t|) ∗
        res ↦|void*| ∗ slot ↦|void*| ∗ rejoin_post p q x y sep limit s w v)%I).
      iSplitL "Ha Hb Hk Hres Hslot Hp Hq Hw"; last first.
      { iIntros (v) "((Ha & Hb & Hk) & Hres & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha");
        [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb");
        [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
      iNext. iIntros (st2) "Hb". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hk"); [by right|apply val_to_of_loc|exact Hk|exact Hlen|].
      iNext. iIntros (st3) "Hk". rewrite (mem_cast_id_int _ _ _ Hi).
      iPoseProof ("Hsplit" $! p q i x (Some y) s (Some sep) limit w with "[] [] Hp Hq Hw")
        as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hq & Hpost)".
      iDestruct "Hpost" as (first mid Hsplit) "Hout".
      iDestruct (test_parts with "Hlend Hout") as (r Hv) "(Htest & Hw & Hr)".
      destruct (ptr_layout _ _ Hv) as [Hptr Hcast].
      iApply wps_assign; [by right|apply val_to_of_loc|].
      iModIntro. iFrame "Hslot". iSplit; first done. iNext. iIntros "Hslot". iModIntro.
      wps_bind. iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|exact Hptr|].
      iNext. iIntros (st4) "Hslot". rewrite Hcast.
      iApply (wps_if_ptr with "Htest"); first done.
      destruct first as [parts|e].
      + iDestruct "Hr" as "(%Hnz & Hr & Hback)". rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hb");
          [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
        iNext. iIntros (st5) "Hb". rewrite mem_cast_id_loc.
        iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|exact Hptr|].
        iNext. iIntros (st6) "Hslot". rewrite mem_cast_id_loc.
        iPoseProof ("Hjoin" $! q r (Some y) parts (Some sep) mid with "[] Hq Hr Hw") as "Hcall";
          first by iPureIntro; exact (proj1 Hsplit).
        iApply (wp_wand with "Hcall"). iIntros (u) "(Hq & Hr & Hpost)".
        iDestruct "Hpost" as (out built Hjoin) "Hout".
        rewrite result_parts. iDestruct "Hout" as "[Href Hw]".
        iDestruct (ref_layout with "Href") as %[Hu Hucast].
        iApply wps_assign; [by right|apply val_to_of_loc|].
        iModIntro. iFrame "Hres". iSplit; first done. iNext. iIntros "Hres". iModIntro.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|exact Hptr|].
        iNext. iIntros (st7) "Hslot". rewrite mem_cast_id_loc.
        iPoseProof ("Hdec" $! (val_of_loc r) (Some parts) built (pending out) with "[Hr Hback] Hw")
          as "Hcall".
        { iExists r. iSplit; first done. iApply ("Hback" with "Hr"). }
        iApply (wp_wand with "Hcall"). iIntros (ignored) "Hafter".
        iDestruct "Hafter" as (after Hrelease) "Hw".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Hres"); [by right|apply val_to_of_loc|exact Hres|exact Hu|].
        iNext. iIntros (st8) "Hres". rewrite Hucast. iApply wps_return.
        iSplitL "Ha Hb Hk".
        { iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
          iSplitL "Hb". { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
          iExists i. by iFrame. }
        iSplitL "Hres". { iExists u. by iFrame. }
        iSplitL "Hslot". { iExists (val_of_loc r). by iFrame. }
        iFrame "Hp Hq". iExists out, after. iSplit.
        { iPureIntro. exists (Returned parts), mid. split; first done. exists built. done. }
        rewrite result_parts. iFrame.
      + iDestruct "Hr" as %->. rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|exact Hptr|].
        iNext. iIntros (st5) "Hslot". rewrite Hcast. iApply wps_return.
        iSplitL "Ha Hb Hk".
        { iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
          iSplitL "Hb". { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
          iExists i. by iFrame. }
        iFrame "Hres". iSplitL "Hslot". { iExists v. by iFrame. }
        iFrame "Hp Hq". iExists (Raised e), mid. iSplit.
        { iPureIntro. exists (Raised e), mid. done. }
        by iFrame.
  Qed.

  Definition yields_text (s : text) (out : api_result O E) after :=
    match out with Returned result => string_view tm after result s | Raised _ => True end.

  (* The returned string has its own reference. A binding can discharge
     this law from immutability and liveness across the list release. *)
  Definition release_preserves_joined :=
    forall parts sep mid result built after s,
      join_call model (Some sep) parts mid (Returned result) built ->
      string_view tm built result s -> release parts None built after ->
      string_view tm after result s.

  Corollary wp_rejoin_text client join split dec p q i x y s sep limit w :
    release_preserves_joined ->
    val_to_Z i ssize_t = Some limit -> string_view tm w y sep ->
    fntbl_entry client (impl_client_rejoin join split dec) -∗
    split_spec model runtime receiver owned_ref FromLeft split -∗
    join_spec model runtime receiver owned_ref join -∗
    decref_spec runtime owned_ref release dec -∗ lend -∗
    text_arg tm receiver p w x s -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP Call (Val client) [Val p; Val q; Val i] {{ v, receiver p x ∗ live_argument receiver q (Some y) ∗
      object_post runtime owned_ref (yields_text s) v }}.
  Proof.
    iIntros (Hstable Hi Hsep) "Hfn Hsplit Hjoin Hdec Hlend Hp Hq Hw".
    iPoseProof (wp_rejoin client join split dec p q i x y s sep limit w Hi Hsep
      with "Hfn Hsplit Hjoin Hdec Hlend Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Haction) "Hout".
    iExists out, after. iFrame. iPureIntro. destruct out as [obj|e]; last done.
    destruct Haction as [[parts|ex] [mid [Hs Hj]]]; last by destruct Hj as [Hbad _].
    destruct Hj as [built [Hj Hr]].
    eapply Hstable; [exact Hj|eapply split_join; eassumption|exact Hr].
  Qed.

  Corollary wp_percent_string client api p q fmt arg s w :
    string_view tm w arg s -> exact_string tm w arg = true ->
    Indexed.contents (arrays model) Indexed.TuplePayload w arg = None ->
    fntbl_entry client (impl_client_format api) -∗ percent_spec model runtime receiver owned_ref api -∗
    text_arg tm receiver p w fmt [37;115] -∗ receiver q arg -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p fmt ∗ receiver q arg ∗
      object_post runtime owned_ref (yields_text s) v }}.
  Proof.
    iIntros (Hs Hx Htuple) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_percent with "Hfn Hapi") as "#Hclient".
    iApply (wp_wand with "(Hclient Hp Hq Hw)"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Haction) "Hout".
    iExists out, after. iFrame. iPureIntro. destruct out; last done.
    eapply percent_exact; eassumption.
  Qed.
End Clients.
