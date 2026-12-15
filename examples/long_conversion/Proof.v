From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text LongLiteral LongConversion.
From SnakeEyes.Iris Require Import Contract LongConversion.
From SnakeEyes.CAPI Require Import Unary Nullary Forward Stack Reference LongConversion.
From SnakeEyes.Examples.LongConversion Require Import Code.
Require SnakeEyes.CAPI.AsciiConversion.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable origin : O -> loc -> iProp Σ.

  Lemma wp_info client api :
    fntbl_entry client (impl_client_info api) -∗
    info_api model runtime owned_ref api -∗ info_api model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw". iApply (wp_forward_nullary with "Hfn").
    iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_parse client api :
    fntbl_entry client (impl_client_parse api) -∗
    parse_api model runtime owned_ref api -∗ parse_api model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p frac] q v input old base w Hv) "Hp Hq Hw".
    iPoseProof ("Hapi" $! (p,frac) q v input old base w with "[//] Hp Hq Hw") as "Hcall".
    unfold AsciiConversion.radix in Hv.
    iApply (wp_forward [("input", PtrOp); ("end", PtrOp); ("base", IntOp i32)] client api
      [val_of_loc p; val_of_loc q; v] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_decimal_client client api p q input lit w :
    parse 10 input = Parsed lit -> count lit <= 6000 ->
    fntbl_entry client (impl_client_decimal api) -∗ parse_api model runtime owned_ref api -∗
    AsciiConversion.name (p,q) input -∗ runtime w None -∗
    WP call_ptr client p {{ v, AsciiConversion.name (p,q) input ∗
      object_post runtime owned_ref (decimal_result model input) v }}.
  Proof.
    iIntros (Hparse Hcount) "Hfn Hapi Hp Hw".
    iPoseProof (wp_decimal model runtime owned_ref api p q input lit w Hparse Hcount
      with "Hapi Hp Hw") as "Hcall".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iApply wps_return.
    iFrame "H". iApply (forget_pointer _ _ Ha with "Ha").
  Qed.

  Lemma wp_from_pointer client api :
    fntbl_entry client (impl_client_from_pointer api) -∗
    from_api model runtime owned_ref origin api -∗ from_api model runtime owned_ref origin client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p n s w Hn) "Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" $! p n s w with "[//] Hp Hw").
  Qed.

  Lemma wp_as_pointer client api :
    fntbl_entry client (impl_client_as_pointer api) -∗
    as_api model runtime receiver api -∗ as_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_recover client api :
    fntbl_entry client (impl_client_as_pointer api) -∗
    recover_api model runtime receiver origin api -∗ recover_api model runtime receiver origin client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h x p n s w Hn) "Hh Hp Horigin Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" $! h x p n s w with "[//] Hh Hp Horigin Hw").
  Qed.

  Definition pointer_post p n s w v :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e,
       restored model pointer_half runtime access p n s w (Raised e)) ∨
     (⌜val_to_loc v = Some p⌝ ∗
       restored model pointer_half runtime access p n s w (Returned n)))%I.

  Lemma wp_roundtrip client take make drop p n s w :
    0 <= n < 2 * pointer_half ->
    fntbl_entry client (impl_client_roundtrip take make drop) -∗
    from_api model runtime owned_ref origin make -∗ recover_api model runtime receiver origin take -∗
    decref_spec runtime owned_ref (release model) drop -∗ borrow receiver owned_ref -∗
    access p n s -∗ runtime w None -∗ WP call_ptr client p {{ pointer_post p n s w }}.
  Proof.
    iIntros (Hn) "Hfn Hmake Htake Hdrop Hborrow Hp Hw".
    iPoseProof (wp_start model runtime receiver owned_ref origin make take drop p n s w Hn
      with "Hmake Htake Hdrop Hborrow Hp Hw") as "Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (o rest ->) "[Ho Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (m tail ->) "[Hm Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Ha _]".
      iExists (λ z, (a ↦|void*| ∗ o ↦|void*| ∗ m ↦|void*| ∗ pointer_post p n s w z)%I).
      iSplitL "Ha Ho Hm Hstart"; last first.
      { iIntros (z) "(Ha & Ho & Hm & Hz)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wp_wand with "Hstart"). iIntros (v) "H".
      iDestruct "H" as (holder Hv) "[Htest H]".
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm").
      iIntros (Hm) "Hm". wps_bind.
      iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
      iNext. iIntros (st1) "Hm". rewrite Hcast.
      iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hfailed]|[%Hnz Hcall]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Ha Ho".
        iSplitL "Hm". { iExists v. by iFrame. } iLeft. iFrame. iPureIntro. apply val_to_of_loc.
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
        iNext. iIntros (st2) "Hm". rewrite Hcast.
        destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
        iApply (wp_wand with "Hcall"). iIntros (z) "[%Hz Hdrop]".
        have Hlen : has_layout_val z void* by apply val_to_loc_length; eauto.
        have Hzcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
        iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Ho"). iIntros (Ho) "Ho".
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
        iNext. iIntros (st3) "Hm". rewrite mem_cast_id_loc.
        iApply (wp_wand with "Hdrop"). iIntros (ignored) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Ho"); [by right|apply val_to_of_loc|exact Ho|exact Hlen|].
        iNext. iIntros (st4) "Ho". rewrite Hzcast. iApply wps_return.
        iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm".
        iFrame "Ha Hm". iSplitL "Ho". { iExists z. by iFrame. }
        iRight. by iFrame.
  Qed.

  (* The recovered address can be used with the caller's original read
     permission. On allocation failure the same fragment is returned. *)
  Corollary wp_live_roundtrip client take make drop p q bytes w :
    bytes ≠ [] ->
    fntbl_entry client (impl_client_roundtrip take make drop) -∗
    from_api model runtime owned_ref origin make -∗ recover_api model runtime receiver origin take -∗
    decref_spec runtime owned_ref (release model) drop -∗ borrow receiver owned_ref -∗
    p ↦{q} bytes -∗ runtime w None -∗ WP call_ptr client p {{ v,
      p ↦{q} bytes ∗ ∃ out after, ⌜roundtrip model pointer_half p.2 w out after⌝ ∗
      ⌜val_to_loc v = Some (match out with Returned _ => p | Raised _ => NULL_loc end)⌝ ∗
      runtime after (pending_error out) }}.
  Proof.
    iIntros (Hbytes) "Hfn Hmake Htake Hdrop Hborrow Hp Hw".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hp") as "#Hbounds".
    iDestruct (loc_in_bounds_in_range_size_t with "Hbounds") as %Hrange.
    have Hn : 0 <= p.2 < 2 * pointer_half.
    { change (0 <= p.2 <= 18446744073709551615) in Hrange.
      change (0 <= p.2 < 18446744073709551616). lia. }
    iPoseProof (wp_roundtrip client take make drop p p.2 (Some (Storage p q bytes)) w Hn
      with "Hfn Hmake Htake Hdrop Hborrow [Hp] Hw") as "Hcall".
    { rewrite /access /=. iFrame "Hp Hbounds". done. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[[%Hv H]|[%Hv H]]".
    - iDestruct "H" as (e) "[(_ & _ & _ & $) H]". iDestruct "H" as (after Hr) "Hw".
      iExists (Raised e), after. by iFrame.
    - iDestruct "H" as "[(_ & _ & _ & $) H]". iDestruct "H" as (after Hr) "Hw".
      iExists (Returned p.2), after. by iFrame.
  Qed.
End Clients.
