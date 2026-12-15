From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary.
From SnakeEyes.CPython Require Import Fields TruthDispatch Probe TypeChecks Payload
  TypeCode TypeOps BaseChain MroLoop.

Local Open Scope string_scope.

Record subtype_symbols := {
  object_type_addr : loc;
  var_size_fn : loc;
  tuple_size_fn : loc;
  base_chain_fn : loc;
  mro_fn : loc;
}.

Section Subtype.
  Context `{!refinedcG Σ}.

  Definition subtype_helpers env : iProp Σ :=
    (fntbl_entry (var_size_fn env) impl_Py_SIZE ∗
     fntbl_entry (tuple_size_fn env) (impl_PyTuple_GET_SIZE (var_size_fn env)) ∗
     fntbl_entry (base_chain_fn env) (impl_type_is_subtype_base_chain (object_type_addr env)) ∗
     fntbl_entry (mro_fn env) (impl_is_subtype_with_mro (tuple_size_fn env) (base_chain_fn env)))%I.

  Definition mro_tuple m base result : iProp Σ :=
    (∃ R types, ⌜result = contains_type base types⌝ ∗ R ∗
       valid_pointer R base ∗ live_types R types ∗
       var_size m (Z.of_nat (length types)) ∗ tuple_entries m 0 types)%I.

  Definition mro_state root m t base result : iProp Σ :=
    ((⌜m = NULL_loc⌝ ∗ base_chain root t base result) ∨ mro_tuple m base result)%I.

  Definition subtype_fields root t base result : iProp Σ :=
    (∃ m, ptr_field t struct__typeobject "tp_mro" m ∗ mro_state root m t base result)%I.

  Definition scan_post frame (Φ : val -> iProp Σ) v : iProp Σ :=
    (mro_arg frame ↦|void*| ∗ type_arg frame ↦|void*| ∗ base_arg frame ↦|void*| ∗
      scan_locals frame ∗ Φ v)%I.

  Lemma wp_mro_stack api size chain m t base Φ :
    fntbl_entry api (impl_is_subtype_with_mro size chain) -∗
    (∀ frame, ⌜scan_layout frame⌝ -∗ mro_arg frame ↦ val_of_loc m -∗
        type_arg frame ↦ val_of_loc t -∗ base_arg frame ↦ val_of_loc base -∗
        scan_locals frame -∗
        WPs Goto "#0" {{ scan_blocks size chain frame, scan_post frame Φ }}) -∗
    WP call_three api m (val_of_loc t) base {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc m; val_of_loc t; val_of_loc base] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|ptr ? tail ? Hptr Htail]; subst.
      inversion Htail as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? endargs ? Hb Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|r [|n [|? ?]]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Hm & Ha & Hb & _)".
      iDestruct "Hlocals" as "(Hi & Hr & Hn & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hi") as %Hi.
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hn") as %Hn.
      set frame := {| mro_arg := ptr; type_arg := a; base_arg := b;
                      index_var := i; result_var := r; length_var := n |}.
      iExists (scan_post frame Φ). iSplitL.
      + iApply ("Hbody" $! frame with "[] Hm Ha Hb [$Hi $Hr $Hn]"). iPureIntro. by constructor.
      + iIntros (v) "(Hm & Ha & Hb & (Hi & Hr & Hn) & HΦ)". by iFrame.
  Qed.

  Local Lemma scan_complete frame Φ m t base v :
    scan_layout frame -> mro_arg frame ↦ val_of_loc m -∗ type_arg frame ↦ val_of_loc t -∗
    base_arg frame ↦ val_of_loc base -∗ scan_locals frame -∗ Φ v -∗ scan_post frame Φ v.
  Proof.
    intros Hlayout. iIntros "Hm Ha Hb Hlocals HΦ".
    iFrame "Hlocals HΦ".
    iSplitL "Hm"; first by iApply (forget_pointer _ _ (mro_layout _ Hlayout) with "Hm").
    iSplitL "Ha"; first by iApply (forget_pointer _ _ (type_layout _ Hlayout) with "Ha").
    by iApply (forget_pointer _ _ (base_layout _ Hlayout) with "Hb").
  Qed.

  Lemma read_mro env m t base result :
    subtype_helpers env -∗
    reads_flag (mro_state (object_type_addr env) m t base result)
      (call_three (mro_fn env) m (val_of_loc t) base) result.
  Proof.
    iIntros "(#Hsize & #Htuple & #Hchain & #Hfn) !>" (Φ) "Hstate HΦ".
    iApply (wp_mro_stack with "Hfn"). iIntros (frame Hlayout) "Hm Ha Hb Hlocals".
    iDestruct "Hlocals" as "(Hi & Hr & Hn)".
    scan_jump. wps_bind.
    iPoseProof (read_local _ m (mro_layout _ Hlayout)) as "#Hptr".
    iDestruct "Hstate" as "[[-> Hlinks]|Hstate]".
    - iPoseProof (flag_function _ _ None with "Hptr") as "#Hnull".
      iApply ("Hnull" with "Hm"). iIntros (v Hv) "Hm".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv). scan_jump. wps_bind.
      iPoseProof (read_local _ t (type_layout _ Hlayout)) as "#Hfirst".
      iPoseProof (read_local _ base (base_layout _ Hlayout)) as "#Hsecond".
      iPoseProof (read_base_chain _ _ t base result with "Hchain") as "#Hread".
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Hfirst" with "Ha"). iIntros "Ha".
      iApply ("Hsecond" with "Hb"). iIntros "Hb".
      iApply ("Hread" with "Hlinks"). iIntros (r Hr) "Hlinks".
      iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hr).
      iIntros (_) "Hr".
      iApply (wps_scan_result _ _ _ _ _ _ Hlayout Hr with "Hr"). iIntros "Hr".
      iApply (scan_complete _ _ _ _ _ _ Hlayout with "Hm Ha Hb [$Hi $Hr $Hn]").
      iApply ("HΦ" with "[]"); first done. iLeft. by iFrame.
    - iDestruct "Hstate" as (R types ->) "(HR & #Hbase & #Hlive & Hlen & Hcells)".
      iAssert (loc_in_bounds m 0) as "#Hbounds".
      { iDestruct "Hlen" as "[#Hbounds _]". iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
      iPoseProof (flag_in_bounds with "Hbounds Hptr") as "#Hnonnull".
      iApply ("Hnonnull" with "Hm"). iIntros (v Hv) "Hm".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv). scan_jump. wps_bind.
      iPoseProof (read_PyTuple_GET_SIZE _ _ m (Z.of_nat (length types)) with "Hsize Htuple") as "#Hget".
      iPoseProof (read_size_call _ m _ _ _ (mro_layout _ Hlayout) with "Hget") as "#Hcall".
      iApply ("Hcall" with "[$Hm $Hlen]"). iIntros (nv Hn) "[Hm Hlen]".
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hn"); first exact (val_to_Z_length _ _ _ Hn).
      iIntros (_) "Hn". iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first done.
      iIntros (_) "Hr". wps_bind.
      iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|]. iNext.
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hi"); first done. iIntros (_) "Hi".
      iApply (wps_scan_loop _ _ _ _ _ types (i2v 0 ssize_t) 0 _ _ _ _ Hlayout ltac:(done) Hn with
        "Hbase Hlive HR Hcells Hm Hb Hi Hn Hr"); first done.
      iIntros (r Hr) "HR Hcells Hm Hb Hlocals".
      iApply (scan_complete _ _ _ _ _ _ Hlayout with "Hm Ha Hb Hlocals").
      iApply ("HΦ" with "[]"); first done. iRight. iExists R, types.
      by iFrame "HR Hbase Hlive Hlen Hcells".
  Qed.

  Lemma read_PyType_IsSubtype api env t base result :
    subtype_helpers env -∗ fntbl_entry api (impl_PyType_IsSubtype (mro_fn env)) -∗
    reads_flag (subtype_fields (object_type_addr env) t base result)
      (call_pair api t base) result.
  Proof.
    iIntros "#Hhelpers #Hfn !>" (Φ) "Hfields HΦ".
    iDestruct "Hfields" as (m) "[Hfield Hstate]".
    iApply (wp_type_pair_named "a" "b" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local a t Ha) as "#Hfirst".
    iPoseProof (read_local b base Hb) as "#Hsecond".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_mro" m ltac:(by eexists)
      with "Hfirst") as "#Hptr".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hptr" with "[$Ha $Hfield]"). iIntros "[Ha Hfield]".
    iApply ("Hfirst" with "Ha"). iIntros "Ha".
    iApply ("Hsecond" with "Hb"). iIntros "Hb".
    iPoseProof (read_mro _ m t base result with "Hhelpers") as "#Hread".
    iApply ("Hread" with "Hstate"). iIntros (v Hv) "Hstate". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iApply ("HΦ" with "[]"); first done. iExists m. iFrame.
  Qed.
End Subtype.
