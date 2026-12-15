From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result SliceIndices.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Indexed Forward Status SliceIndices.
From SnakeEyes.Examples.SliceIndices Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : indices_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Lemma wp_adjust client api :
    fntbl_entry client (impl_client_adjust api) -∗ adjust_api api -∗ adjust_api client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v p q d len raw [Hv Hlength] [Hd Hvalid]) "Hp Hq".
    iPoseProof ("Hapi" $! v p q d len raw with "[] [] Hp Hq") as "Hcall"; [by auto|by auto|].
    unfold index_value in Hv, Hd.
    iApply (wp_forward [("length", IntOp ssize_t); ("start", PtrOp); ("stop", PtrOp);
      ("step", IntOp ssize_t)] client api [v; val_of_loc p; val_of_loc q; d]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_unpack client api :
    fntbl_entry client (impl_client_unpack api) -∗
    unpack_api model runtime receiver api -∗ unpack_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h [p q r] old x args w Hx) "Hh Hp Hw".
    iPoseProof ("Hapi" $! h (Triple p q r) old x args w with "[//] Hh Hp Hw") as "Hcall".
    iApply (wp_forward [("receiver", PtrOp); ("start", PtrOp); ("stop", PtrOp);
      ("step", PtrOp)] client api [val_of_loc h; val_of_loc p; val_of_loc q; val_of_loc r]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    legacy_api model runtime receiver api -∗ legacy_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h v [p q r] old x args len w [Hv Hlength] Hx) "Hh Hp Hw".
    iPoseProof ("Hapi" $! h v (Triple p q r) old x args len w with "[] [//] Hh Hp Hw") as "Hcall";
      first by auto.
    unfold index_value in Hv.
    iApply (wp_forward [("receiver", PtrOp); ("length", IntOp ssize_t); ("start", PtrOp);
      ("stop", PtrOp); ("step", PtrOp)] client api
      [val_of_loc h; v; val_of_loc p; val_of_loc q; val_of_loc r]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_get_ex client api :
    fntbl_entry client (impl_client_get_ex api) -∗
    extended_api model runtime receiver api -∗ extended_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h v [p q r] t old size x args len w [Hv Hlength] Hx) "Hh Hp Ht Hw".
    iPoseProof ("Hapi" $! h v (Triple p q r) t old size x args len w with "[] [//] Hh Hp Ht Hw")
      as "Hcall"; first by auto.
    unfold index_value in Hv.
    iApply (wp_forward [("receiver", PtrOp); ("length", IntOp ssize_t); ("start", PtrOp);
      ("stop", PtrOp); ("step", PtrOp); ("count", PtrOp)] client api
      [val_of_loc h; v; val_of_loc p; val_of_loc q; val_of_loc r; val_of_loc t]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Definition count_post h x args len w v : iProp Σ :=
    (receiver h x ∗ ∃ out after,
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      ⌜count_call model (max_int ssize_t) args len w out after⌝ ∗
      runtime after (pending_error out))%I.

  (* Do not read an uninitialized local if unpacking fails, even after
     some of the earlier output positions have been written. *)
  Lemma wp_count client adjust unpack h v x args len w :
    val_to_Z v ssize_t = Some len -> 0 <= len -> slice_view model w x args ->
    fntbl_entry client (impl_client_count adjust unpack) -∗
    unpack_api model runtime receiver unpack -∗ adjust_api adjust -∗
    receiver h x -∗ runtime w None -∗
    WP call_index client h v {{ count_post h x args len w }}.
  Proof.
    iIntros (Hv Hlength Hx) "Hfn #Hunpack #Hadjust Hh Hw".
    have Hsize := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc client) [val_of_loc h; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [exact Hsize|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (q rest ->) "[Hq Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (r tail ->) "[Hr Htail]".
      iDestruct (big_sepL2_cons_inv_r with "Htail") as (p last ->) "[Hp Hlast]".
      iDestruct (big_sepL2_nil_inv_r with "Hlast") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1 as [|b ? t2 ? Hb H2]; subst.
      inversion H2; subst. simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ ret, ((a ↦|void*| ∗ b ↦|it_layout ssize_t|) ∗
        q ↦|it_layout ssize_t| ∗ r ↦|it_layout ssize_t| ∗ p ↦|it_layout ssize_t| ∗
        count_post h x args len w ret)%I).
      iSplitL "Ha Hb Hp Hq Hr Hh Hw"; last first.
      { iIntros (ret) "((Ha & Hb) & Hq & Hr & Hp & Hret)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
      iApply @wp_value. iApply @wp_value. iApply @wp_value.
      iDestruct "Hp" as (u Hu Hp) "Hp". iDestruct "Hq" as (s Hs Hq) "Hq".
      iDestruct "Hr" as (t Ht Hr) "Hr".
      iPoseProof ("Hunpack" $! h (Triple p q r) (Triple u s t) x args w with
        "[//] Hh [Hp Hq Hr] Hw") as "Hcall"; first by iFrame.
      iApply (wp_wand with "Hcall"). iIntros (ret) "H".
      iDestruct "H" as (out Hcode) "[Hh H]".
      iDestruct "H" as (written after H) "[(Hp & Hq & Hr) Hw]".
      iAssert (a ↦|void*|)%I with "[Ha]" as "Ha".
      { iExists (val_of_loc h). iFrame. eauto using val_of_loc_n_length. }
      iApply (wps_if _ _ _ _ _ _ _ _ Hcode).
      destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|exact Hb|exact Hsize|].
        iNext. iIntros (st2) "Hb". rewrite (mem_cast_id_int _ _ _ Hv).
        iApply @wp_value. iApply @wp_value.
        destruct (unpack_success model (max_int ssize_t) args w written after ltac:(done) H) as [raw [-> Hstep]].
        iDestruct "Hr" as (d [Hlayout_r Hd]) "Hr". unfold index_value in Hd.
        iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|exact Hlayout_r|
          exact (val_to_Z_length _ _ _ Hd)|].
        iNext. iIntros (st3) "Hr". rewrite (mem_cast_id_int _ _ _ Hd).
        iPoseProof ("Hadjust" $! v p q d len raw with "[] [] Hp Hq") as "Hcall";
          [by iPureIntro|by iPureIntro|].
        iApply (wp_wand with "Hcall"). iIntros (z) "Hout".
        iDestruct "Hout" as (n Hn ->) "[Hp Hq]".
        iApply wps_return. iFrame "Ha". iSplitL "Hb".
        { iExists v. by iFrame. }
        iSplitL "Hq". { iApply (number_layout with "Hq"). }
        iSplitL "Hr". { iExists d. iFrame. iSplit; [iPureIntro; exact (val_to_Z_length _ _ _ Hd)|done]. }
        iSplitL "Hp". { iApply (number_layout with "Hp"). }
        iFrame "Hh". iExists (Returned (slice_length len raw)), after. iFrame.
        iSplit; first done. iPureIntro. exists raw. done.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) ssize_t) 1); [done|done|]. iNext.
        iApply wps_return. iFrame "Ha". iSplitL "Hb".
        { iExists v. by iFrame. }
        iSplitL "Hq". { iApply (output_layout with "Hq"). }
        iSplitL "Hr". { iApply (output_layout with "Hr"). }
        iSplitL "Hp". { iApply (output_layout with "Hp"). }
        iFrame "Hh". iExists (Raised e), after. iFrame. iSplit; first done.
        iPureIntro. exists written. done.
  Qed.

  Corollary wp_count_bounds client adjust unpack h v x args len w :
    val_to_Z v ssize_t = Some len -> 0 <= len -> slice_view model w x args ->
    fntbl_entry client (impl_client_count adjust unpack) -∗
    unpack_api model runtime receiver unpack -∗ adjust_api adjust -∗
    receiver h x -∗ runtime w None -∗
    WP call_index client h v {{ z, receiver h x ∗ ∃ n err after,
      ⌜val_to_Z z ssize_t = Some n⌝ ∗ runtime after err ∗
      ⌜match err with
       | None => 0 <= n <= len /\ exists written,
           extended model (max_int ssize_t) args len w (Returned tt) written (Some n) after
       | Some _ => n = -1
       end⌝ }}.
  Proof.
    iIntros (Hv Hlength Hx) "Hfn Hunpack Hadjust Hh Hw".
    iPoseProof (wp_count client adjust unpack h v x args len w Hv Hlength Hx
      with "Hfn Hunpack Hadjust Hh Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (z) "[$ H]".
    iDestruct "H" as (out after Hz H) "Hw".
    iExists (encode_result id (-1) out).1, (pending_error out), after. iFrame.
    iSplit; first done. iPureIntro. destruct out as [n|e]; last done.
    eapply count_result; [done|done|exact H].
  Qed.
End Clients.
