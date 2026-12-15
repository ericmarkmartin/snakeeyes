From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Comparison.
From SnakeEyes.CAPI Require Import Branch Stack Reference Calls Status.
From SnakeEyes.CPython Require Import TruthDispatch IterSearchCalls
  CompareFrame CompareIdentity CompareTruth.

Local Open Scope string_scope.

Section Compare.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable truth : O -> effect W bool E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : bool_symbols.

  (* For the method-based comparison model this inclusion is the
     definition of truth_and_release. Other models may allow more. *)
  Definition cb_cleanup :=
    forall z w out after, cleanup release z (truth z) w out after ->
      truth_and_release model z w out after.

  Local Definition cb_post p q x y op w v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ comparison_post runtime owned model RichBool op x y w v)%I.

  Lemma wps_cb_call f p q i x y op w :
    cb_cleanup -> cf_layout (it_layout i32) f -> val_to_Z i i32 = Some (comparison_code op) ->
    identity_shortcut model op x y = None ->
    cb_helpers truth release runtime owned env -∗
    comparison_spec runtime receiver owned model Rich (cb_compare env) -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    cf_args f p q i -∗ cf_result f ↦|void*| -∗ cf_extra f ↦|it_layout i32| -∗
    WPs Goto "#1" {{ cb_blocks env f, cf_post (it_layout i32) f (cb_post p q x y op w) }}.
  Proof.
    iIntros (Hcleanup Hl Hi Hnone) "#Hhelpers #Hcompare Hp Hq Hw (Ha & Hb & Hc) Hr He".
    have [Ha [Hb [Hc [Hr _]]]] := Hl.
    compare_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
    iDestruct (cf_close_args _ _ _ _ _ _ Hl Hi with "[$Ha $Hb $Hc]") as "(Ha & Hb & Hc)".
    iPoseProof ("Hcompare" $! p q i x y op w with "[] Hp Hq Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hq & Hout)".
    iDestruct "Hout" as (out mid Hcompare) "Hresult". destruct out as [z|e].
    - iDestruct "Hresult" as "[Href Hw]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
      iPoseProof "Hhelpers" as "(#Hheap & _)".
      iDestruct ("Hheap" $! r z mid) as "(#Hlive & _)".
      iAssert (loc_in_bounds r 0) as "#Hbounds".
      { iDestruct ("Hlive" with "[$Hz $Hw]") as "[$ _]". }
      iApply (wps_store_present _ _ _ _ _ _ _ _ Hv Hnz with "Hbounds Hr"). iIntros "Hr".
      compare_jump.
      iApply (wps_cb_truth _ _ _ _ _ _ _ _ _ _ Hr with "Hhelpers Hz Hw Hr He").
      iIntros (b) "Hr He Hout".
      iDestruct "Hout" as (out after Htruth) "Hstatus".
      iFrame "Ha Hb Hc Hr He Hp Hq". iExists out, after. iFrame. iPureIntro.
      rewrite compare_bool_effect Hnone. exists (Returned z), mid. split; first done.
      by apply Hcleanup.
    - iDestruct "Hresult" as "[%Hv Hw]".
      iApply (wps_store_absent _ _ _ _ _ _ _ Hv with "Hr"). iIntros "Hr".
      compare_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iFrame. iExists (Raised e), mid. iSplit; last by iFrame.
      iPureIntro. rewrite compare_bool_effect Hnone. by exists (Raised e), mid.
  Qed.

  Theorem wp_PyObject_RichCompareBool api :
    cb_cleanup ->
    compare_identity model runtime receiver -∗ cb_helpers truth release runtime owned env -∗
    comparison_spec runtime receiver owned model Rich (cb_compare env) -∗
    fntbl_entry api (compare_bool_body env) -∗
    comparison_spec runtime receiver owned model RichBool api.
  Proof.
    iIntros (Hcleanup) "#Hid #Hhelpers #Hcompare #Hfn !>". iIntros (p q i x y op w Hi) "Hp Hq Hw".
    iApply (wp_compare_frame _ "ok" (it_layout i32) _ _ _ _ op (cb_post p q x y op w)
      with "Hfn"); [done|done|done|done|].
    iIntros (f Hl) "Hargs Hr He".
    iApply (wps_compare_identity _ _ _ env _ _ _ _ _ _ _ _ _ Hl Hi with
      "Hid Hargs Hr He Hp Hq Hw"). iIntros "Hp Hq Hw".
    destruct (identity_shortcut model op x y) as [b|] eqn:Hshort.
    - rewrite /cb_entry /cb_post. iFrame. iExists (Returned b), w. iSplit.
      + iPureIntro. rewrite compare_bool_effect Hshort. done.
      + by destruct b; iFrame.
    - rewrite /cb_entry.
      iIntros "Hargs Hr He".
      by iApply (wps_cb_call _ _ _ _ _ _ _ _ Hcleanup Hl Hi Hshort with
        "Hhelpers Hcompare Hp Hq Hw Hargs Hr He").
  Qed.
End Compare.
