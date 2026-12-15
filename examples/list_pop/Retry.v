From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Stack Indexed Unary Exception Reference.
From SnakeEyes.Palladium Require Import RetryOnce.
From SnakeEyes.Examples.ListPop Require Import Code.

Section Body.
  Context `{!refinedcG Σ}.
  Variable clear pop p : loc.
  Variable iv : val.
  Variable Φ : val -> iProp Σ.

  Definition retry_steps z : iProp Σ :=
    (∃ h, ⌜val_to_loc z = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ WP Call (Val clear) [] {{ _, WP call_index pop p iv {{ Φ }} }}) ∨
       (⌜h.2 ≠ 0⌝ ∗ Φ (val_of_loc h))))%I.

  Lemma wp_retry_steps client n :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_pop clear pop) -∗
    WP call_index pop p iv {{ retry_steps }} -∗ WP call_index client p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hpop".
    iApply (wp_call (val_of_loc client) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? first ? Ha Hfirst]; subst.
      inversion Hfirst as [|b ? rest ? Hb Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|c [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hc _]".
      iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout ssize_t| ∗ c ↦|void*| ∗ Φ r)%I).
      iSplitL; last first.
      { iIntros (r) "(Ha & Hb & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hpop"). iIntros (z) "H".
      iDestruct "H" as (h Hz) "[Htest H]".
      have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id z PtrOp by intros st; rewrite /mem_cast /= Hz.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
      iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hclear]|[%Hnz Hreturn]]".
      + rewrite bool_decide_false; last by intros Hbad; apply Hbad.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_wand with "Hclear"). iIntros (ignored) "Hretry".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
        iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
        iApply (wp_wand with "Hretry"). iIntros (r) "Hr".
        iApply wps_return. iFrame "Hr".
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
        by iExists z; iFrame.
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply wps_return. iFrame "Hreturn".
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
        by iApply (forget_pointer with "Hc").
  Qed.
End Body.

Section Recovery.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable attempt : effect W O E.
  Variable dismiss : E -> W -> W -> Prop.
  Variable pop p : loc.
  Variable iv : val.
  Variable w : W.
  Variable R : iProp Σ.

  (* Reopening a caller's frame at the initial world is insufficient
     in general. Prove the second call for the actual state left by
     cleanup, including side effects of the discarded exception. *)
  Definition attempts : iProp Σ :=
    (□ ∀ fresh, ⌜fresh = w ∨ recovered_state attempt dismiss w fresh⌝ -∗
      R -∗ runtime fresh None -∗
      WP call_index pop p iv {{ v, R ∗ object_post runtime owned (attempt fresh) v }})%I.

  Lemma wp_retry_at client clear n :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_pop clear pop) -∗ attempts -∗
    clear_spec runtime dismiss clear -∗ owned_test owned wp_if_precond -∗ R -∗ runtime w None -∗
    WP call_index client p iv {{ v, R ∗ object_post runtime owned (retry_once attempt dismiss w) v }}.
  Proof.
    iIntros (Hi) "Hfn #Hattempt #Hclear #Htest HR Hw".
    iApply (wp_retry_steps clear pop p iv _ client n Hi with "Hfn").
    iPoseProof ("Hattempt" $! w with "[] HR Hw") as "Hfirst"; first by iLeft.
    iApply (wp_wand with "Hfirst"). iIntros (z) "[HR H]".
    iDestruct "H" as (out mid Hrun) "H". destruct out as [y|e].
    - iDestruct "H" as "[Href Hw]". iDestruct "Href" as (h [Hz Hnz]) "Hy".
      iDestruct ("Htest" with "Hy") as "[Hcond Hy]".
      iExists h. iFrame "Hcond". iSplit; first done. iRight.
      iSplit; first done. iFrame "HR". iExists (Returned y), mid.
      iSplit; first by iPureIntro; left; exists y.
      rewrite /new_ref_result /=. iFrame "Hw". iExists h. iFrame "Hy".
      iPureIntro. split; first apply val_to_of_loc. done.
    - iDestruct "H" as "[%Hz Hw]". iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
      iPoseProof ("Hclear" $! mid (Some e) with "Hw") as "H".
      iApply (wp_wand with "H"). iIntros (_) "H". iDestruct "H" as (fresh Hclear) "Hw".
      have Hfresh : recovered_state attempt dismiss w fresh by exists e, mid.
      iPoseProof ("Hattempt" $! fresh with "[] HR Hw") as "Hsecond"; first by iRight.
      iApply (wp_wand with "Hsecond"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hretry) "H". iExists out, after. iFrame.
      iPureIntro. right. by exists fresh.
  Qed.
End Recovery.
