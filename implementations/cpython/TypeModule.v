From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TypeInfo.
From SnakeEyes.CAPI Require Import Branch Stack Observation Reference TypeInfo.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck GCNewCode GCType CFunctionClass
  TypeModuleCode ModuleFields ModuleError.

Local Open Scope string_scope.

Definition get_module_impl env test :=
  impl_PyType_GetModule (module_type_error env) (module_missing env) (module_static env)
    test (module_report env).

Ltac module_jump :=
  iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Direct.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* Only heap types contain the ht_module field. *)
  Definition origin_fields h (heap : bool) p : iProp Σ :=
    (if heap then module_link h p ∗ □ wp_if_precond p else emp)%I.

  Definition origin_access : iProp Σ :=
    (□ ∀ h cls w, ⌜usable model w cls⌝ -∗ receiver h cls -∗ runtime w None -∗
      ∃ flags p, ⌜feature flags 512 = heap_type model w cls⌝ ∗
        ⌜borrowed live address w (origin model w cls) (val_of_loc p)⌝ ∗
        collector_flags h flags ∗ origin_fields h (heap_type model w cls) p ∗
        (collector_flags h flags -∗ origin_fields h (heap_type model w cls) p -∗
          receiver h cls ∗ runtime w None))%I.

  Lemma wps_direct_error blocks Φ env why a b h cls w :
    has_layout_loc a void* -> usable model w cls -> module_problem_at model why w cls ->
    module_error_spec model runtime receiver env why -∗
    a ↦ val_of_loc h -∗ b ↦|void*| -∗ receiver h cls -∗ runtime w None -∗
    (∀ e after, ⌜fail model (module_reason why) cls w e after⌝ -∗ receiver h cls -∗
      runtime after (Some e) -∗ Φ (val_of_loc NULL_loc)) -∗
    WPs (expr: module_error_call env why a; Return (Val NULL_loc))
      {{ blocks, local_post a b Φ }}.
  Proof.
    iIntros (Ha Hcls Hproblem) "#Herr Ha Hb Hh Hw Hnext".
    iPoseProof (wp_module_error _ _ _ env why _ _ _ _ Ha Hcls Hproblem
      with "Herr Ha Hh Hw") as "Hcall".
    wps_bind. iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (e after He) "(Ha & Hh & Hw)".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha Hb".
    by iApply ("Hnext" with "[] Hh Hw").
  Qed.

  Theorem wp_PyType_GetModule api env test :
    fntbl_entry api (get_module_impl env test) -∗
    fntbl_entry test impl__PyType_HasFeature -∗ origin_access -∗
    module_error_spec model runtime receiver env StaticClass -∗
    module_error_spec model runtime receiver env MissingModule -∗
    module_api model runtime receiver live address api.
  Proof.
    iIntros "#Hapi #Htest #Haccess #Hstatic #Hmissing !>" (h cls w Hcls) "Hh Hw".
    iDestruct ("Haccess" with "[] Hh Hw") as (flags p Hheap Hp)
      "(Hflags & Hfields & Hclose)"; first done.
    iApply (wp_one_local "type" "et" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". module_jump. wps_bind.
    iPoseProof (read_local a h Ha) as "#Hlocal".
    iPoseProof (read_static_type _ _ _ flags _ with "Htest Hlocal") as "#Hread".
    iApply ("Hread" with "[$Ha $Hflags]"). iIntros (r Hr) "[Ha Hflags]".
    rewrite Hheap in Hr. destruct (heap_type model w cls) eqn:Hkind; last first.
    - iApply (wps_if _ _ _ _ _ _ _ _ Hr). module_jump.
      iDestruct ("Hclose" with "Hflags Hfields") as "[Hh Hw]".
      iApply (wps_direct_error _ _ _ StaticClass _ _ _ _ _ Ha Hcls Hkind
        with "Hstatic Ha Hb Hh Hw").
      iIntros (e after He) "Hh Hw". iFrame "Hh". iExists (Raised e), after.
      iSplit.
      { iPureIntro. rewrite /type_module /find_module /origin Hkind. by exists e. }
      iSplit; first by iPureIntro; apply val_to_of_loc. done.
    - iApply (wps_if _ _ _ _ _ _ _ _ Hr). module_jump. module_jump.
      wps_bind. iApply wp_operand. iApply ("Hlocal" with "Ha"). iIntros "Ha".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply wp_cast_int_null; first done. iNext. iApply wp_right_operand.
      iDestruct "Hfields" as "[Hlink #Hvalid]".
      iPoseProof (read_module_link b h p Hb) as "#Hmodule".
      iApply ("Hmodule" with "[$Hb $Hlink]"). iIntros "[Hb Hlink]".
      iApply (wp_null_left with "Hvalid").
      rewrite /origin Hkind in Hp. destruct (associated model w cls) as [m|] eqn:Hm.
      + have Hnon : p ≠ NULL_loc.
        { destruct Hp as (_ & Hp & Hnz). rewrite val_to_of_loc in Hp. injection Hp as ->.
          intros Heq. rewrite Heq in Hnz. done. }
        rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        module_jump. module_jump. wps_bind. iApply ("Hmodule" with "[$Hb $Hlink]").
        iIntros "[Hb Hlink]". iApply wps_return.
        iDestruct ("Hclose" with "Hflags [$Hlink $Hvalid]") as "[Hh Hw]".
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iFrame "Ha Hb Hh". iExists (Returned m), w. iSplit.
        { iPureIntro. by rewrite /type_module /find_module /origin Hkind Hm. }
        by iFrame.
      + rewrite /borrowed val_to_of_loc in Hp. injection Hp as ->.
        rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        module_jump. iDestruct ("Hclose" with "Hflags [$Hlink $Hvalid]") as "[Hh Hw]".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wps_direct_error _ _ _ MissingModule _ _ _ _ _ Ha Hcls (conj Hkind Hm)
          with "Hmissing Ha Hb Hh Hw").
        iIntros (e after He) "Hh Hw". iFrame "Hh". iExists (Raised e), after.
        iSplit.
        { iPureIntro. rewrite /type_module /find_module /origin Hkind Hm. by exists e. }
        iSplit; first by iPureIntro; apply val_to_of_loc. done.
  Qed.
End Direct.
