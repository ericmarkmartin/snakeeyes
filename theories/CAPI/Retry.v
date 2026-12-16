From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception RetryOnce.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Stack Forward Unary Exception Reference.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Check the generated blocks after substituting the actual stack
   locations. The two calls must use the same callee and argument loads. *)
Definition blocks (clear api : loc) params ls (c : loc) : gmap label stmt :=
  let call := Call (Val api) (zip_with load_arg params ls) in
  (<["#0" :=
       (Val c) <-{ PtrOp } call ;
       if{PtrOp, Some "#1"}: use{PtrOp} (Val c)
       then Goto "#2" else Goto "#3"
   ]> $ <["#1" := expr: (Call (Val clear) []) ; Return call
   ]> $ <["#2" := Return (use{PtrOp} (Val c))
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition retries (params : list parameter) tmp (fn : function) clear api :=
  f_args fn = (stack_arg <$> params) /\ f_local_vars fn = [(tmp, void*)] /\
  f_init fn = "#0" /\
  ∀ (ls : list loc) (c : loc), length ls = length params ->
    (subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1)
      (val_of_loc <$> (ls ++ [c]))) <$> f_code fn) = blocks clear api params ls c.

Ltac check_retry :=
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  intros ls c Hlen;
  repeat match goal with
  | H : length ?xs = _ |- _ => is_var xs; destruct xs; simpl in H; try discriminate
  | H : S _ = S _ |- _ => injection H; clear H; intros H
  end; reflexivity.

Section Body.
  Context `{!refinedcG Σ}.
  Variable clear api : loc.
  Variable vs : list val.
  Variable Φ : val -> iProp Σ.

  Definition retry_steps z : iProp Σ :=
    (∃ h, ⌜val_to_loc z = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ WP Call (Val clear) [] {{ _, WP Call (Val api) (Val <$> vs) {{ Φ }} }}) ∨
       (⌜h.2 ≠ 0⌝ ∗ Φ (val_of_loc h))))%I.

  Lemma wp_retry_steps params tmp fn client :
    retries params tmp fn clear api -> Forall2 well_typed vs params ->
    fntbl_entry client fn -∗
    WP Call (Val api) (Val <$> vs) {{ retry_steps }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros ((Ha & Hloc & Hinit & Hbody) Hvs) "Hfn Hcall".
    iApply (wp_call (val_of_loc client) vs with "Hfn").
    - apply val_to_of_loc.
    - rewrite Ha. clear Ha Hbody. induction Hvs as [|v a vs params [Hv _] _ IH]; constructor; done.
    - iNext. iIntros (ls locals Hlayout) "Hargs Hlocals".
      rewrite Ha in Hlayout. have Hlen := Forall2_length _ _ _ Hlayout.
      rewrite !length_fmap in Hlen. iEval (rewrite Hloc) in "Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hnum.
      destruct locals as [|c [|? ?]]; try discriminate.
      iDestruct "Hlocals" as "[Hc _]".
      iExists (λ r, (([∗ list] l; a ∈ ls; (stack_arg <$> params), l ↦|a.2|) ∗
                       c ↦|void*| ∗ Φ r)%I).
      iSplitL; last first.
      { iIntros (r) "(Hls & Hc & Hr)". rewrite Ha Hloc. simpl. by iFrame. }
      rewrite Hinit (Hbody ls c Hlen) /blocks.
      set attempt_call := Call (Val api) (zip_with load_arg params ls).
      iApply wps_goto. { reflexivity. }
      iNext. wps_bind.
      iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs"). iIntros "Hargs".
      iApply (wp_wand with "Hcall"). iIntros (z) "H".
      iDestruct "H" as (h Hz) "[Htest H]".
      have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id z PtrOp by intros st; rewrite /mem_cast /= Hz.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
      iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hclear]|[%Hnz Hreturn]]".
      + rewrite bool_decide_false; last by intros Hbad; apply Hbad.
        iApply wps_goto. { reflexivity. }
        iNext. iApply wps_goto. { reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_wand with "Hclear"). iIntros (ignored) "Hretry".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
        iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs").
        iIntros "Hargs".
        iApply (wp_wand with "Hretry"). iIntros (r) "Hr".
        iApply wps_return. iFrame "Hr".
        iSplitL "Hargs"; first by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
        by iExists z; iFrame.
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
        iApply wps_goto. { reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply wps_return. iFrame "Hreturn".
        iSplitL "Hargs"; first by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
        by iApply (forget_pointer with "Hc").
  Qed.
End Body.

Section Recovery.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable attempt : effect W O E.
  Variable dismiss : E -> W -> W -> Prop.
  Variable api : loc.
  Variable vs : list val.
  Variable w : W.
  Variable R : iProp Σ.

  (* Reopening a caller's frame at the initial world is insufficient
     in general. Prove the second call for the actual state left by
     cleanup, including side effects of the discarded exception. *)
  Definition attempts : iProp Σ :=
    (□ ∀ fresh, ⌜fresh = w ∨ recovered_state attempt dismiss w fresh⌝ -∗
      R -∗ runtime fresh None -∗
      WP Call (Val api) (Val <$> vs) {{ v, R ∗ object_post runtime owned (attempt fresh) v }})%I.

  Lemma wp_retry_at params tmp fn client clear :
    retries params tmp fn clear api -> Forall2 well_typed vs params ->
    fntbl_entry client fn -∗ attempts -∗
    clear_spec runtime dismiss clear -∗ owned_test owned wp_if_precond -∗ R -∗ runtime w None -∗
    WP Call (Val client) (Val <$> vs) {{ v, R ∗ object_post runtime owned (retry_once attempt dismiss w) v }}.
  Proof.
    iIntros (Hfn Hvs) "Hfn #Hattempt #Hclear #Htest HR Hw".
    iApply (wp_retry_steps clear api vs _ params tmp fn client Hfn Hvs with "Hfn").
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
