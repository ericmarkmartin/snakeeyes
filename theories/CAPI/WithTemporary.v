From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Temporary ReuseInput.
From SnakeEyes.CAPI Require Import Unary Stack Reference Binding ObjectCall.
Local Open Scope string_scope.

Inductive temporary_source := SavedResult | OriginalInput.

Definition select_input {A} source (input saved : A) : A :=
  match source with SavedResult => saved | OriginalInput => input end.

Definition with_temporary_using (source : temporary_source) (make invoke drop : loc) : function := {|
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
      "result" <-{ PtrOp } Call (invoke) [@{expr} use{PtrOp} (select_input source "receiver" "temporary") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{PtrOp} ("result"))
    ]> $
    <[ "#3" := Goto "#1" ]> $∅
  )%E
|}.

Definition with_temporary := with_temporary_using SavedResult.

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

  Definition saved_pointer drop (Φ : val -> iProp Σ) h r :=
    (⌜∃ k, val_to_loc r = Some k⌝ ∗ WP call_ptr drop h {{ _, Φ r }})%I.

  (* Keep the borrowed arguments available across the branch. The
     continuation can then choose the unary or keyed call convention. *)
  Lemma wps_choose_pointer invoke drop Φ Q Ψ c z yes no join :
    c ↦|void*| -∗ temporary_steps invoke drop Φ z -∗
    ((c ↦|void*| -∗ (∀ v, ⌜val_to_loc v = Some NULL_loc⌝ -∗ Φ v) -∗ WPs no {{ Q, Ψ }}) ∧
     (∀ h, ⌜has_layout_loc c void*⌝ -∗ c ↦ val_of_loc h -∗
       WP invoke h {{ saved_pointer drop Φ h }} -∗ WPs yes {{ Q, Ψ }})) -∗
    WPs (Val c <-{PtrOp} Val z;
      if{PtrOp,join}: use{PtrOp} (Val c) then yes else no) {{ Q, Ψ }}.
  Proof.
    iIntros "Hc H Hk".
    iDestruct (test_temporary invoke drop Φ Φ z with "H []") as "H"; first by auto.
    iDestruct "H" as (h Hz) "[Htest H]".
    have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
    wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
    iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[-> Hnull]|[%Hnz Hcall]]".
    - rewrite bool_decide_false; last by intros H; apply H.
      iDestruct "Hk" as "[Hk _]". iApply ("Hk" with "[Hc] Hnull"). by iExists z; iFrame.
    - rewrite bool_decide_true; last by intros ->.
      destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
      iDestruct "Hk" as "[_ Hk]". by iApply ("Hk" with "[//] Hc Hcall").
  Qed.

  Lemma wps_save_pointer drop Φ Q Ψ c v h r :
    has_layout_loc c void* ->
    c ↦ val_of_loc h -∗ v ↦|void*| -∗ saved_pointer drop Φ h r -∗
    (c ↦|void*| -∗ v ↦|void*| -∗ Φ r -∗ Ψ r) -∗
    WPs (Val v <-{PtrOp} Val r;
      expr: (Call (drop) [@{expr} use{PtrOp} (Val c)]);
      Return (use{PtrOp} (Val v))) {{ Q, Ψ }}.
  Proof.
    iIntros (Hc) "Hc Hv [%Hr Hdrop] Hk". destruct Hr as [obj Hr].
    have Hlen : has_layout_val r void* by apply val_to_loc_length; eauto.
    have Hmem : mem_cast_id r PtrOp by intros st'; rewrite /mem_cast /= Hr.
    iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Hv"). iIntros (Hv) "Hv".
    wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_deref with "Hv"); [by right|apply val_to_of_loc|exact Hv|exact Hlen|].
    iNext. iIntros (st2) "Hv". rewrite Hmem. iApply wps_return.
    iApply ("Hk" with "Hc [Hv] Hpost"). iExists r. by iFrame.
  Qed.

  Lemma wp_selected_pointer source invoke (s v c p h : loc) (Φ : val -> iProp Σ) :
    has_layout_loc s void* -> has_layout_loc c void* ->
    s ↦ val_of_loc p -∗ c ↦ val_of_loc h -∗
    (s ↦|void*| -∗ c ↦ val_of_loc h -∗ WP call_ptr invoke (select_input source p h) {{ Φ }}) -∗
    WP Call (Val invoke) [@{expr} use{PtrOp}
      (subst_l [("receiver", val_of_loc s); ("result", val_of_loc v); ("temporary", val_of_loc c)]
        (Var (select_input source "receiver" "temporary")))] {{ Φ }}.
  Proof.
    iIntros (Hs Hc) "Hs Hc Hcall". destruct source.
    - iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs". by iApply ("Hcall" with "Hs Hc").
    - iApply (wp_call_pointer with "Hs"); first done. iIntros "Hs".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs". by iApply ("Hcall" with "Hs Hc").
  Qed.

  Lemma wp_with_temporary_using source client make invoke drop p Φ :
    fntbl_entry client (with_temporary_using source make invoke drop) -∗
    WP call_ptr make p {{ temporary_steps
      (λ h, call_ptr invoke (select_input source p h)) drop Φ }} -∗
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
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_pointer (λ h, call_ptr invoke (select_input source p h))
        drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
        iFrame "Hs Hv Hc". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + iIntros (h Hc) "Hc Hinvoke".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_selected_pointer source invoke s v c p h _ Hs Hc with "Hs Hc").
        iIntros "Hs Hc".
        iApply (wp_wand with "Hinvoke"). iIntros (r) "Hsaved".
        iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.

  Lemma wp_with_temporary client make invoke drop p Φ :
    fntbl_entry client (with_temporary make invoke drop) -∗
    WP call_ptr make p {{ temporary_start invoke drop Φ }} -∗
    WP call_ptr client p {{ Φ }}.
  Proof. exact (wp_with_temporary_using SavedResult client make invoke drop p Φ). Qed.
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

Section Reuse.
  Context `{!refinedcG Σ}.
  Context {W O E A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : loc -> A -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first next : A -> effect W O E.

  Lemma wp_reuse_input client make invoke drop p a w :
    fntbl_entry client (with_temporary_using OriginalInput make invoke drop) -∗
    unary_spec runtime argument first (object_binding owned (call_ptr make)) -∗
    unary_spec runtime argument next (object_binding owned (call_ptr invoke)) -∗
    decref_spec runtime owned release drop -∗ owned_test owned wp_if_precond -∗
    argument p a -∗ runtime w None -∗
    WP call_ptr client p {{ v, argument p a ∗ object_post runtime owned
      (chain (first a) (λ y, cleanup release y (next a)) w) v }}.
  Proof.
    iIntros "Hfn Hmake Hinvoke Hdrop Htest Hp Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_reuse_input runtime argument owned pointer_value wp_if_precond
      release first next (projected_binding (call_ptr make) id)
      (projected_binding (call_ptr invoke) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p a w with "Hmake Hinvoke Hdrop Htest Hp Hw") as "H".
    iPoseProof (wp_with_temporary_using OriginalInput client make invoke drop p
      (reuse_post runtime argument owned pointer_value release first next p a w)
      with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Reuse.
