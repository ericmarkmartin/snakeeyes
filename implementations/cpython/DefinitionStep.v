From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Reference Stack.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck TruthDispatch TypeOps GCType
  ModuleFields DefinitionCase DefinitionFrame.

Local Open Scope string_scope.

Section Step.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable w : W.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable def : loc.
  Variable R : iProp Σ.

  Definition definition_result p answer :=
    (⌜borrowed live address w answer (val_of_loc p)⌝ ∗ □ wp_if_precond p)%I.

  Lemma no_definition : ⊢ definition_result NULL_loc None.
  Proof. iSplit; first by iPureIntro; apply val_to_of_loc. by iModIntro; iApply wp_if_precond_null. Qed.

  Definition search_node mro i cls : iProp Σ :=
    (∃ h, tuple_entry mro i h ∗ definition_fields model w live address def R h cls)%I.

  Lemma wps_search_step env f mro iv i cls Φ :
    loop_layout f -> val_to_Z iv ssize_t = Some i ->
    search_helpers env -∗ valid_pointer R def -∗ R -∗ search_node mro i cls -∗
    find_def_arg f ↦ val_of_loc def -∗ find_mro f ↦ val_of_loc mro -∗
    find_i f ↦ iv -∗ find_res f ↦ val_of_loc NULL_loc -∗ search_temps f -∗
    (∀ p, definition_result p (matches model w def cls) -∗ R -∗ search_node mro i cls -∗
      find_def_arg f ↦ val_of_loc def -∗ find_mro f ↦ val_of_loc mro -∗
      find_i f ↦ iv -∗ find_res f ↦ val_of_loc p -∗ search_temps f -∗
      WPs Goto (if present (matches model w def cls) then "#4" else "__cerb_continue0")
        {{ search_blocks env f, Φ }}) -∗
    WPs Goto "#3" {{ search_blocks env f, Φ }}.
  Proof.
    iIntros (Hl Hi) "(_ & _ & #Hread & #Hheap & _) #Hdef HR Hnode Hb Ho Hi Hr (Hs & Hht & Hm) Hnext".
    iDestruct "Hnode" as (h) "[Hentry Hfields]".
    iDestruct "Hfields" as (flags Hflags) "[Hflags Hlink]".
    search_jump. wps_bind.
    iPoseProof (read_tuple_item _ _ mro iv i h (find_mro_layout _ Hl)
      (find_i_layout _ Hl) Hi) as "#Hitem".
    iApply ("Hitem" with "[$Ho $Hi $Hentry]"). iIntros "(Ho & Hi & Hentry)".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". wps_bind.
    iPoseProof (read_local _ h Hs) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iPoseProof (read_static_type _ _ _ flags _ with "Hheap Hcast") as "#Htest".
    iApply ("Htest" with "[$Hs $Hflags]"). iIntros (v Hv) "[Hs Hflags]".
    iAssert (((if heap_type model w cls then definition_link model w live address def R h cls
      else emp) -∗ search_node mro i cls)%I) with "[Hentry Hflags]" as "Hback".
    { iIntros "Hlink". iExists h. iFrame "Hentry". iExists flags. by iFrame. }
    rewrite Hflags in Hv. iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (heap_type model w cls) eqn:Hkind; last first.
    - search_jump. have Hnone : matches model w def cls = None by rewrite /matches /origin Hkind.
      rewrite Hnone. iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply ("Hnext" $! NULL_loc with "[] HR (Hback Hlink) Hb Ho Hi Hr [$Hs $Hht $Hm]").
      iApply no_definition.
    - search_jump. search_jump.
      iApply (wps_class_module_test model w live address def R _ _ _ _ _ _ _ _ cls _ _ _
        Hs (find_def_layout _ Hl) Hkind with "Hread Hdef HR Hlink Hs Hb Hht Hm").
      iIntros (p Hm) "HR Hlink Hhit Hs Hb Hht Hm".
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iDestruct ("Hback" with "Hlink") as "Hnode".
      destruct (matches model w def cls) as [x|] eqn:Hmatch.
      + search_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
        iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
        iPoseProof (forget_pointer _ _ (find_res_layout _ Hl) with "Hr") as "Hr".
        iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
        iIntros (_) "Hr".
        by iApply ("Hnext" $! p with "Hhit HR Hnode Hb Ho Hi Hr [$Hs $Hht $Hm]").
      + search_jump. search_jump.
        iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
        iApply ("Hnext" $! NULL_loc with "[] HR Hnode Hb Ho Hi Hr [$Hs $Hht $Hm]").
        iApply no_definition.
  Qed.
End Step.
