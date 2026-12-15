From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Temporary.
From SnakeEyes.CAPI Require Import Unary Stack Reference Binding ObjectCall.
Local Open Scope string_scope.

Definition with_temporary (make invoke drop : loc) : function := {|
  f_args := [("receiver", void*)];
  f_local_vars := [("result", void*); ("temporary", void*)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "temporary" <-{ PtrOp } Call (make) [@{expr} use{PtrOp} ("receiver") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("temporary")
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" := Return (NULL) ]> $
    <[ "#2" :=
      "result" <-{ PtrOp } Call (invoke) [@{expr} use{PtrOp} ("temporary") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{PtrOp} ("result"))
    ]> $
    <[ "#3" := Goto "#1" ]> $∅
  )%E
|}.

Section Client.
  Context `{!refinedcG Σ}.

  (* The two paths expose exactly the continuation of run_temporary.
     A failed first call returns null. A failed second call still
     releases the temporary while preserving the exception. *)
  Definition temporary_steps (invoke : loc -> expr) (drop : loc) (Φ : val -> iProp Σ) v : iProp Σ :=
    ((⌜pointer_value v None⌝ ∗ ∀ z, ⌜pointer_value z None⌝ -∗ Φ z) ∨
      (∃ h, ⌜pointer_value v (Some h)⌝ ∗ wp_if_precond h ∗
        WP invoke h {{ r, ⌜∃ value, pointer_value r value⌝ ∗
          WP Call (Val drop) [Val v] {{ _, Φ r }} }}))%I.

  Definition temporary_start (invoke drop : loc) :=
    temporary_steps (call_ptr invoke) drop.

  Definition temporary_test (invoke : loc -> expr) (drop : loc) (Φ : val -> iProp Σ) v : iProp Σ :=
    (∃ h, ⌜val_to_loc v = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ ∀ z, ⌜val_to_loc z = Some NULL_loc⌝ -∗ Φ z) ∨
       (⌜h.2 <> 0⌝ ∗ WP invoke h {{ r,
         ⌜∃ k, val_to_loc r = Some k⌝ ∗ WP call_ptr drop h {{ _, Φ r }} }})))%I.

  (* Recover the C pointer layouts needed to store, test and release
     the temporary. A null return may be forwarded as-is or rebuilt. *)
  Lemma test_temporary invoke drop Φ Ψ v :
    temporary_steps invoke drop Φ v -∗ (∀ r, Φ r -∗ Ψ r) -∗
    temporary_test invoke drop Ψ v.
  Proof.
    iIntros "H Hpost". iDestruct "H" as "[[%Hz Hnull]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iIntros (z Hz'). iApply "Hpost". by iApply "Hnull".
    - iDestruct "H" as (h [Hz Hnz]) "[Ht H]".
      iExists h. iFrame "Ht". iSplit; first done. iRight. iSplit; first done.
      destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (r) "[%Hr H]". iSplit.
      + iPureIntro. destruct Hr as [[k|] Hr]; [exists k; exact (proj1 Hr)|by exists NULL_loc].
      + iApply (wp_wand with "H"). iIntros (u) "H". by iApply "Hpost".
  Qed.

  Lemma wp_with_temporary client make invoke drop p Φ :
    fntbl_entry client (with_temporary make invoke drop) -∗
    WP call_ptr make p {{ temporary_start invoke drop Φ }} -∗
    WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Hs _]".
      iExists (λ r, (s ↦|void*| ∗ v ↦|void*| ∗ c ↦|void*| ∗ Φ r)%I).
      iSplitL "Hs Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer with "Hs"); first done. iIntros "Hs".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iDestruct (test_temporary (call_ptr invoke) drop Φ Φ z with "H []") as "H"; first by auto.
      iDestruct "H" as (h Hz) "[Htest H]".
      have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
      iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hnull]|[%Hnz Hinvoke]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Hs Hv". iSplitL "Hc"; first by iExists z; iFrame.
        iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
        iApply (wp_wand with "Hinvoke"). iIntros (r) "[%Hr Hdrop]". destruct Hr as [obj Hr].
        have Hlen : has_layout_val r void* by apply val_to_loc_length; eauto.
        have Hmem : mem_cast_id r PtrOp by intros st'; rewrite /mem_cast /= Hr.
        iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Hv"). iIntros (Hv) "Hv".
        wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Hv"); [by right|apply val_to_of_loc|exact Hv|exact Hlen|].
        iNext. iIntros (st2) "Hv". rewrite Hmem. iApply wps_return.
        iFrame "Hs Hc Hpost". iExists r. by iFrame.
  Qed.
End Client.

Section Unary.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first next : O -> effect W O E.

  Lemma wp_unary_temporary client make invoke drop p x w :
    fntbl_entry client (with_temporary make invoke drop) -∗
    unary_spec runtime receiver first (object_binding owned (call_ptr make)) -∗
    unary_spec runtime receiver next (object_binding owned (call_ptr invoke)) -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned
      (chain (first x) (λ y, cleanup release y (next y)) w) v }}.
  Proof.
    iIntros "Hfn Hmake Hinvoke Hdrop Hloan Hp Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_unary_temporary runtime receiver owned pointer_value wp_if_precond
      release first next (projected_binding (call_ptr make) id)
      (projected_binding (call_ptr invoke) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p x w with "Hmake Hinvoke Hdrop Hloan Hp Hw") as "H".
    iPoseProof (wp_with_temporary client make invoke drop p
      (temporary_post runtime receiver owned pointer_value release first next p x w)
      with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Unary.
