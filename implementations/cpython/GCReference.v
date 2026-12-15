From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck Increment Immortal CountWord
  ReferenceWrappers GCNewCode.

Local Open Scope string_scope.

Definition tracer_address rt := rt at{struct_runtime}ₗ "ref_tracer".

Definition new_reference_blocks rt (a tracer data : loc) :=
  subst_stmt [("op", val_of_loc a); ("tracer", val_of_loc tracer); ("data", val_of_loc data)]
    <$> f_code (impl_new_reference rt).

Local Ltac reference_jump :=
  iApply wps_goto;
    [rewrite /new_reference_blocks lookup_fmap; cbn [impl_new_reference f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Reference.
  Context `{!refinedcG Σ}.

  Definition tracer_disabled rt : iProp Σ :=
    (loc_in_bounds rt (ly_size struct_runtime) ∗
     ptr_field (tracer_address rt) struct__reftracer_runtime_state "tracer_func" NULL_loc)%I.

  Definition count_space p : iProp Σ :=
    (loc_in_bounds p (ly_size struct__object) ∗ p ↦|it_layout i64|)%I.

  Lemma initial_count p :
    has_layout_loc p (it_layout i64) ->
    loc_in_bounds p (ly_size struct__object) -∗ p ↦ i2v 1 i64 -∗ low_count p 1 ∗ upper_half p.
  Proof.
    iIntros (Hp) "#Hb Hp".
    have Hlow : low_word p = p by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
    have Hfull : full_word p = p by rewrite /full_word /GetMemberLoc /= shift_loc_0.
    destruct (split_words (i2v 1 i64) 1 ltac:(done) ltac:(done)) as (lo & hi & Hbytes & Hlo & Hhi).
    iEval (rewrite Hbytes heap_mapsto_app (val_to_Z_length _ _ _ Hlo)) in "Hp". iDestruct "Hp" as "[Hlo Hhi]".
    rewrite /low_count /upper_half Hlow Hfull. iSplitL "Hlo".
    - iFrame "Hb". iSplit.
      + iPureIntro. apply (has_layout_loc_trans _ _ _ Hp). change (2 ≤ 3)%nat. lia.
      + iExists lo, 1%Qp. iFrame. iPureIntro. by split; [|right].
    - iSplit; first done. iExists hi. iSplit; done.
  Qed.

  Lemma wp_new_reference api rt p :
    fntbl_entry api (impl_new_reference rt) -∗ count_space p -∗ tracer_disabled rt -∗
    WP call_ptr api p {{ _, low_count p 1 ∗ upper_half p ∗ tracer_disabled rt }}.
  Proof.
    iIntros "Hapi [#Hb Hp] [#Hrt Htracer]".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tracer [|data [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Ht & Hd & _)".
      iExists (λ _, (a ↦|void*| ∗ tracer ↦|void*| ∗ data ↦|void*| ∗
        low_count p 1 ∗ upper_half p ∗ tracer_disabled rt)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Ht & Hd & Hpost)". by iFrame. }
      fold (new_reference_blocks rt a tracer data). reference_jump. wps_bind.
      iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_get_member _ (val_of_loc p) p struct__object "ob_refcnt" ⊤ with "Hb"); [apply val_to_of_loc|by eexists|].
      iNext. rewrite /GetMemberLoc /= shift_loc_0.
      iApply (wps_store _ _ _ (IntOp i64) with "Hp"); first done.
      iIntros (Hp) "Hp". iDestruct (initial_count _ Hp with "Hb Hp") as "[Hlo Hhi]".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      reference_jump. rewrite /AddrOf. wps_bind.
      iApply (wp_get_member _ (val_of_loc rt) rt struct_runtime "ref_tracer" ⊤ with "Hrt"); [apply val_to_of_loc|by eexists|].
      iNext. fold (tracer_address rt).
      iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
      iIntros (Ht) "Ht". wps_bind. iApply wp_left_operand.
      iPoseProof (read_local _ (tracer_address rt) Ht) as "#Hlocal".
      iPoseProof (read_field _ _ _ struct__reftracer_runtime_state "tracer_func" NULL_loc
        ltac:(by eexists) with "Hlocal") as "#Hread".
      iApply ("Hread" with "[$Ht $Htracer]"). iIntros "[Ht Htracer]".
      iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros Hne; apply Hne.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      reference_jump. reference_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      reference_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht". by iFrame "Hrt ∗".
  Qed.

  Lemma wp__Py_NewReference api helper rt p :
    fntbl_entry api (impl__Py_NewReference helper) -∗
    fntbl_entry helper (impl_new_reference rt) -∗ count_space p -∗ tracer_disabled rt -∗
    WP call_ptr api p {{ _, low_count p 1 ∗ upper_half p ∗ tracer_disabled rt }}.
  Proof.
    iIntros "Hapi Hhelper Hp Htracer".
    iApply (wp_reference_frame _ _ "op" _ p with "Hapi"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /reference_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_new_reference with "Hhelper Hp Htracer") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iFrame "Hpost". by iApply (forget_pointer with "Ha").
  Qed.
End Reference.
