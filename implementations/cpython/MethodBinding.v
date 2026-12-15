From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Attributes Methods.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck GCNewCode
  MethodDispatch MethodLookupFrame MethodFeature MethodGetter MethodLookupModel.

Local Open Scope string_scope.

Section Binding.
  Context `{!refinedcG Σ} {W A E : Type} `{Countable Id}.
  Variable model : method_model W Id A E.
  Variable key : list Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver descriptor_owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable locate : A -> addr.
  Variable env : lookup_symbols.

  Local Notation attrs := (method_attrs model).
  Local Notation find := (find_special attrs key).
  Local Notation post := (method_lookup_post model key runtime receiver target_owned).

  Theorem wps_bind_method f p x r d u w :
    has_layout_loc (ml_self f) void* -> has_layout_loc (ml_unbound f) void* ->
    has_layout_loc (ml_result f) void* -> find w x = Some d ->
    fntbl_entry (ml_type env) HashSlotCode.impl_Py_TYPE -∗
    fntbl_entry (ml_feature env) impl__PyType_HasFeature -∗
    descriptor_entries model key runtime receiver descriptor_owned target_owned locate env -∗
    receiver p x -∗ descriptor_owned r d -∗ runtime w None -∗ u ↦|it_layout i32| -∗
    ml_self f ↦ val_of_loc p -∗ ml_name f ↦|void*| -∗ ml_unbound f ↦ val_of_loc u -∗
    ml_result f ↦ val_of_loc r -∗ lookup_temps f -∗
    WPs Goto "#1" {{ lookup_blocks env f, lookup_post f (post p x w u) }}.
  Proof.
    iIntros (Ha Hc Hr Hfind) "#Htype #Hfeature (#Haccess & #Htransfer & #Hget)
      Hp Hdesc Hw Hu Ha Hb Hc Hr (Hg & Ho & Hd)".
    iDestruct ("Haccess" $! p x r d w with "[] Hp Hdesc Hw")
      as (t flags Hdir) "[Hfields Hclose]"; first done.
    rewrite /descriptor_fields. iDestruct "Hfields" as "(Hobj & Hflags & Hgetter)".
    lookup_jump. wps_bind.
    iPoseProof (read_descriptor_test _ _ r t flags Hr with "Htype Hfeature") as "#Htest".
    iApply ("Htest" with "[$Hr $Hobj $Hflags]"). iIntros (test Htest) "[[Hr Hobj] Hflags]".
    iApply (wps_if _ _ _ _ _ _ _ _ Htest).
    destruct (feature flags method_descriptor_bit) eqn:Hmethod.
    - lookup_jump. iApply (wps_record_unbound _ _ _ _ true _ Hc with "Hc Hu").
      iIntros (Hu) "Hc Hu".
      iDestruct ("Hclose" with "[$Hobj $Hflags]") as "(Hp & Hdesc & Hw)".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wps_lookup_return _ _ _ _ Hr with "[$Ha $Hb $Hc $Hg $Ho $Hd] Hr").
      iApply (plain_post _ _ _ _ _ _ _ _ _ _ _ _ true Hu Hfind Hdir
        with "Htransfer Hp Hdesc Hw Hu"). discriminate.
    - lookup_jump. iApply (wps_record_unbound _ _ _ _ false _ Hc with "Hc Hu").
      iIntros (Hu) "Hc Hu". wps_bind.
      set target := locate <$> getter (descriptor attrs w d).
      iPoseProof (read_getter _ _ r t target Hr with "Htype") as "#Hread".
      iApply ("Hread" with "[$Hr $Hobj $Hgetter]"). iIntros "[[Hr Hobj] Hgetter]".
      iDestruct ("Hclose" with "[$Hobj $Hflags $Hgetter]") as "(Hp & Hdesc & Hw)".
      iApply (wps_store _ _ _ PtrOp with "Hg"); first apply val_of_loc_n_length.
      iIntros (Hg) "Hg". wps_bind.
      iPoseProof (read_local _ (pointer target) Hg) as "#Hlocal".
      iPoseProof (flag_function _ _ target with "Hlocal") as "#Hvalid".
      iApply ("Hvalid" with "Hg"). iIntros (v Hv) "Hg".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv). subst target.
      destruct (getter (descriptor attrs w d)) as [g|] eqn:Hgetter.
      + iDestruct ("Hget" $! p x r d w g with "[] [] [] Hp Hdesc Hw")
          as (owner) "[Howner Hcall]"; [done|done|done|].
        iApply (wps_lookup_getter _ _ _ _ _ (locate g) _ Ha Hr Hg
          with "Htype Howner Ha Hb Hc Hr Hg Ho Hd").
        iIntros "Howner". iApply (wp_wand with "(Hcall Howner)"). iIntros (val) "H".
        iDestruct "H" as (new ->) "Hdrop". iExists new. iSplit; first done.
        iApply (wp_wand with "Hdrop"). iIntros (ignored) "H".
        iDestruct "H" as (out after Hstep) "(Htarget & Hp & Hw)".
        by iApply (getter_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hu Hfind Hdir Hgetter Hstep
          with "Htarget Hp Hw Hu").
      + lookup_jump. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Hg with "Hg") as "Hg".
        iApply (wps_lookup_return _ _ _ _ Hr with "[$Ha $Hb $Hc $Hg $Ho $Hd] Hr").
        by iApply (plain_post _ _ _ _ _ _ _ _ _ _ _ _ false Hu Hfind Hdir
          with "Htransfer Hp Hdesc Hw Hu").
  Qed.
End Binding.
