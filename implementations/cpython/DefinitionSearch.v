From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch TypeOps Payload ModuleFields
  DefinitionCase DefinitionFrame DefinitionStep DefinitionLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Search.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable w : W.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable def : loc.
  Variable R : iProp Σ.

  (* The first MRO entry is the original class, checked separately.
     No permission for tuple entry zero is needed. *)
  Definition search_tail h (order : list O) : iProp Σ :=
    (∃ mro, module_order h mro ∗ var_size mro (1 + Z.of_nat (length order)) ∗
      search_nodes model w live address def R mro 1 order)%I.

  Definition search_fields h cls : iProp Σ :=
    (definition_fields model w live address def R h cls ∗
      if heap_type model w cls then
        if matches model w def cls is Some _ then emp else search_tail h (mro_tail model w cls)
      else emp)%I.

  Lemma wps_lookup_tail env f h order Φ :
    has_layout_loc (find_type_arg f) void* -> has_layout_loc (find_def_arg f) void* ->
    search_helpers env -∗ valid_pointer R def -∗ R -∗ search_tail h order -∗
    find_type_arg f ↦ val_of_loc h -∗ find_def_arg f ↦ val_of_loc def -∗ search_space f -∗
    (∀ p, definition_result w live address p (first_match model w def order) -∗ R -∗
      search_tail h order -∗ find_type_arg f ↦ val_of_loc h -∗ find_def_arg f ↦ val_of_loc def -∗
      search_space f -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#1" {{ search_blocks env f, Φ }}.
  Proof.
    iIntros (Ha Hb) "#Hhelpers #Hdef HR Htail Ha Hb (Hr & Ho & Hi & Hn & Htemps) Hnext".
    iDestruct "Hhelpers" as "(#Hsize & #Htuple & #Hdefread & #Hheap & #Hlookup)".
    iDestruct "Htail" as (mro) "(Horder & Hlen & Hnodes)".
    search_jump. wps_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
    iIntros (Hr) "Hr". wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_lookup_mro _ h mro with "Hlookup") as "#Hread".
    iApply ("Hread" with "Horder"). iIntros "Horder".
    iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
    iIntros (Ho) "Ho". wps_bind.
    iPoseProof (read_PyTuple_GET_SIZE _ _ mro (1 + Z.of_nat (length order))
      with "Hsize Htuple") as "#Hget".
    iPoseProof (read_size_call _ mro _ _ _ Ho with "Hget") as "#Hcall".
    iApply ("Hcall" with "[$Ho $Hlen]"). iIntros (nv Hn) "[Ho Hlen]".
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hn"); first exact (val_to_Z_length _ _ _ Hn).
    iIntros (Hnloc) "Hn". wps_bind.
    iApply (wp_cast_int _ _ (i2v 1 ssize_t) 1); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hi"); first done. iIntros (Hi) "Hi".
    have Hl : loop_layout f by constructor.
    iApply (wps_search_loop model w live address def R env f mro (i2v 1 ssize_t) nv 1 _ order _
      Hl ltac:(done) Hn eq_refl with
      "[$Hsize $Htuple $Hdefread $Hheap $Hlookup] Hdef HR Hnodes Hb Ho Hi Hn Hr Htemps").
    iIntros (p) "Hfound HR Hnodes Hb Hspace".
    iApply ("Hnext" with "Hfound HR [Horder Hlen Hnodes] Ha Hb Hspace").
    iExists mro. by iFrame.
  Qed.

  Lemma wp_get_module_by_def api env h cls :
    fntbl_entry api (search_body env) -∗ search_helpers env -∗
    valid_pointer R def -∗ R -∗ search_fields h cls -∗
    WP call_pair api h def {{ v, ∃ p, ⌜v = val_of_loc p⌝ ∗
      definition_result w live address p (find_module model (ByDefinition def) cls w) ∗
      R ∗ search_fields h cls }}.
  Proof.
    iIntros "Hapi #Hhelpers #Hdef HR [Hfields Htail]".
    iDestruct "Hfields" as (flags Hflags) "[Hflags Hlink]".
    iPoseProof "Hhelpers" as "(_ & _ & #Hread & #Hheap & _)".
    iApply (wp_search_frame _ _ _ _ _ with "Hapi").
    iIntros (f Ha Hb) "Ha Hb Hht Hm Hspace".
    search_jump. wps_bind.
    iPoseProof (read_local _ h Ha) as "#Hlocal".
    iPoseProof (read_static_type _ _ _ flags _ with "Hheap Hlocal") as "#Htest".
    iApply ("Htest" with "[$Ha $Hflags]"). iIntros (v Hv) "[Ha Hflags]".
    iAssert (((if heap_type model w cls then definition_link model w live address def R h cls
      else emp) -∗ definition_fields model w live address def R h cls)%I)
      with "[Hflags]" as "Hback".
    { iIntros "Hlink". iExists flags. by iFrame. }
    rewrite Hflags in Hv. iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    rewrite /find_module /search_fields. destruct (heap_type model w cls) eqn:Hkind; last first.
    - search_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iFrame "Ha Hb Hht Hm Hspace". iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply no_definition. iFrame "HR Htail". by iApply "Hback".
    - search_jump.
      iApply (wps_class_module_test model w live address def R _ _ _ _ _ _ _ _ cls _ _ _
        Ha Hb Hkind with "Hread Hdef HR Hlink Ha Hb Hht Hm").
      iIntros (p Hm) "HR Hlink Hhit Ha Hb Hht Hm".
      iDestruct ("Hback" with "Hlink") as "Hfields".
      cbn [first_match]. destruct (matches model w def cls) as [x|] eqn:Hmatch.
      + search_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
        iApply wps_return.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
        iFrame "Ha Hb Hht Hm Hspace". iExists p. iSplit; first done.
        by iFrame "Hhit HR Hfields Htail".
      + search_jump. iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
        iApply (wps_lookup_tail _ _ _ _ _ Ha Hb with "Hhelpers Hdef HR Htail Ha Hb Hspace").
        iIntros (q) "Hfound HR Htail Ha Hb Hspace".
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iFrame "Ha Hb Hht Hm Hspace". iExists q. iSplit; first done.
        by iFrame "Hfound HR Hfields Htail".
  Qed.
End Search.
