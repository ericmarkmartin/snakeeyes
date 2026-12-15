From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Modules TypeInfo.
From SnakeEyes.CAPI Require Import Reference Stack.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck TruthDispatch GCType TypeModuleCode
  ModuleFields DefinitionGuard.

Local Open Scope string_scope.

Definition class_module_test (reader a b ht m : loc) join yes no :=
  (Val ht <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a));
   Val m <-{PtrOp} use{PtrOp} ((use{PtrOp} (Val ht)) at{struct_heaptype} "ht_module");
   if{IntOp i32, join}: module_guard reader m b then Goto yes else Goto no)%E.

Section Search.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable w : W.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable def : loc.
  Variable R : iProp Σ.

  Definition definition_record p obj : iProp Σ :=
    (if obj is Some x then
      ⌜p = address w x ∧ live w x⌝ ∗
      ∃ d, ⌜modules (registry model) w x = Some d⌝ ∗
        definition_cell p (definition d) ∗ definition_valid R def (definition d)
    else ⌜p = NULL_loc⌝)%I.

  Definition definition_link h cls : iProp Σ :=
    (∃ p, module_link h p ∗ definition_record p (associated model w cls))%I.

  Definition definition_fields h cls : iProp Σ :=
    (∃ flags, ⌜feature flags 512 = heap_type model w cls⌝ ∗ collector_flags h flags ∗
      if heap_type model w cls then definition_link h cls else emp)%I.

  Definition definition_hit p (answer : option O) : iProp Σ :=
    (if answer is Some x then
       ⌜borrowed live address w (Some x) (val_of_loc p)⌝ ∗ □ wp_if_precond p
     else emp)%I.

  Lemma matches_definition cls x d :
    heap_type model w cls = true -> associated model w cls = Some x ->
    modules (registry model) w x = Some d ->
    matches model w def cls = if bool_decide (definition d = Some def) then Some x else None.
  Proof.
    intros Hheap Hx Hd. rewrite /matches /origin Hheap Hx Hd.
    destruct (definition d) as [q|]; last by rewrite bool_decide_false.
    destruct (same_ptr model q def) as [->|Hne].
    - by rewrite bool_decide_true.
    - by rewrite bool_decide_false; last congruence.
  Qed.

  Lemma wp_candidate reader b m p cls (Φ : val -> iProp Σ) :
    has_layout_loc b void* -> has_layout_loc m void* -> heap_type model w cls = true ->
    fntbl_entry reader impl__PyModule_GetDef -∗ valid_pointer R def -∗ R -∗
    definition_record p (associated model w cls) -∗ b ↦ val_of_loc def -∗ m ↦ val_of_loc p -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z (present (matches model w def cls)))⌝ -∗
      R -∗ definition_record p (associated model w cls) -∗ definition_hit p (matches model w def cls) -∗
      b ↦ val_of_loc def -∗ m ↦ val_of_loc p -∗ Φ v) -∗
    WP module_guard reader m b {{ Φ }}.
  Proof.
    iIntros (Hb Hm Hheap) "#Hread #Hdef HR Hrecord Hb Hm Hnext".
    destruct (associated model w cls) as [x|] eqn:Hx.
    - iDestruct "Hrecord" as "[%Hp Hrecord]".
      iDestruct "Hrecord" as (d Hd) "[Hcell #Hvalid]".
      iDestruct (field_bounds with "Hcell") as "#Hbound".
      iDestruct (loc_in_bounds_ptr_in_range with "Hbound") as %[Hlo _].
      change (1 ≤ p.2)%Z in Hlo.
      iPoseProof (read_module_guard _ _ _ _ _ _ _ Hm Hb with "Hread Hdef Hvalid") as "#Hguard".
      iApply ("Hguard" with "[$Hm $Hcell $Hb $HR]"). iIntros (v Hv) "((Hm & Hcell) & Hb & HR)".
      rewrite (matches_definition _ _ _ Hheap Hx Hd).
      iApply ("Hnext" with "[] HR [Hcell] [] Hb Hm").
      + by destruct (bool_decide (definition d = Some def)).
      + iSplit; first done. iExists d. by iFrame "Hvalid ∗".
      + destruct (bool_decide (definition d = Some def)); last done.
        iSplit; last by iModIntro; iApply wp_if_precond_alloc.
        iPureIntro. destruct Hp as [Hp Hlive]. rewrite /borrowed val_to_of_loc -Hp. repeat split; try done. lia.
    - iDestruct "Hrecord" as %->. rewrite /matches /origin Hheap Hx.
      iPoseProof (read_missing_module reader m b Hm) as "#Hguard".
      iApply ("Hguard" with "Hm"). iIntros (v Hv) "Hm".
      by iApply ("Hnext" with "[] HR [] [] Hb Hm").
  Qed.

  (* The same code tests the requested class and an MRO entry. *)
  Lemma wps_class_module_test blocks Φ reader a b ht m h cls join yes no :
    has_layout_loc a void* -> has_layout_loc b void* -> heap_type model w cls = true ->
    fntbl_entry reader impl__PyModule_GetDef -∗ valid_pointer R def -∗ R -∗
    definition_link h cls -∗ a ↦ val_of_loc h -∗ b ↦ val_of_loc def -∗
    ht ↦|void*| -∗ m ↦|void*| -∗
    (∀ p, ⌜has_layout_loc m void*⌝ -∗ R -∗ definition_link h cls -∗
      definition_hit p (matches model w def cls) -∗ a ↦ val_of_loc h -∗
      b ↦ val_of_loc def -∗ ht ↦|void*| -∗ m ↦ val_of_loc p -∗
      WPs Goto (if present (matches model w def cls) then yes else no) {{ blocks, Φ }}) -∗
    WPs class_module_test reader a b ht m join yes no {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hheap) "#Hread #Hdef HR Hfields Ha Hb Hht Hm Hnext".
    iDestruct "Hfields" as (p) "[Hlink Hrecord]".
    rewrite /class_module_test. wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hht"); first apply val_of_loc_n_length.
    iIntros (Hht) "Hht". wps_bind.
    iPoseProof (read_module_link ht h p Hht) as "#Hget".
    iApply ("Hget" with "[$Hht $Hlink]"). iIntros "[Hht Hlink]".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". iPoseProof (forget_pointer _ _ Hht with "Hht") as "Hht".
    wps_bind. iApply (wp_candidate _ _ _ _ _ _ Hb Hm Hheap with "Hread Hdef HR Hrecord Hb Hm").
    iIntros (v Hv) "HR Hrecord Hhit Hb Hm".
    iSpecialize ("Hnext" $! p with "[//] HR [Hrecord Hlink] Hhit Ha Hb Hht Hm").
    { iExists p. by iFrame. }
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). by destruct (present (matches model w def cls)).
  Qed.
End Search.
