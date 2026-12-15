From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TypeInfo.
From SnakeEyes.CAPI Require Import Binary Branch Reference Observation Stack StackPair TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code Proof.
From SnakeEyes.CPython Require Import TruthDispatch BufferMethods TypeModuleCode ModuleError
  DefinitionFrame DefinitionStep DefinitionSearch.

Local Open Scope string_scope.

Definition by_def_impl errors search :=
  impl_PyType_GetModuleByDef (module_type_error errors) (module_unmatched errors)
    search (module_report errors).

Ltac by_def_jump :=
  iApply wps_goto; [by rewrite /pair_local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Lookup.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Local Opaque find_module.

  (* Expose the error call only if the search really misses. *)
  Lemma wp_module_by_def_at api errors search env h cls w def R (Φ : val -> iProp Σ) :
    fntbl_entry api (by_def_impl errors search) -∗
    fntbl_entry search (search_body env) -∗ search_helpers env -∗ valid_pointer R def -∗ R -∗
    search_fields model w live address def R h cls -∗
    (∀ p, ⌜borrowed live address w (find_module model (ByDefinition def) cls w) (val_of_loc p)⌝ -∗
      R -∗ search_fields model w live address def R h cls -∗
      if find_module model (ByDefinition def) cls w is Some _ then Φ (val_of_loc p)
      else ∀ a, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc h -∗
        WP module_error_call errors UnmatchedDefinition a
        {{ _, a ↦ val_of_loc h ∗ Φ (val_of_loc p) }}) -∗
    WP call_pair api h def {{ Φ }}.
  Proof.
    iIntros "Hapi Hsearch #Hhelpers #Hdef HR Hfields Hnext".
    iApply (wp_pair_local (void*) "type" "def" "module" with "Hapi"); [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm". by_def_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (wp_get_module_by_def model w live address def R _ _ h cls
      with "Hsearch Hhelpers Hdef HR Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (p ->) "([%Hp #Hvalid] & HR & Hfields)".
    iSpecialize ("Hnext" $! p with "[] HR Hfields"); first done.
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply (wp_pointer_null with "Hvalid").
    iAssert (a ↦ val_of_loc h -∗ m ↦ val_of_loc p -∗ Φ (val_of_loc p) -∗
      WPs Goto "#1" {{ pair_local_blocks (by_def_impl errors search) "type" "def" "module" a b m,
                      λ v, a ↦|void*| ∗ b ↦|void*| ∗ m ↦|void*| ∗ Φ v }})%I
        with "[Hb]" as "Hreturn".
    { iIntros "Ha Hm Hpost". by_def_jump. wps_bind.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame. }
    destruct (find_module model (ByDefinition def) cls w) as [x|] eqn:Hfind.
    - have Hnon : p ≠ NULL_loc.
      { destruct Hp as (_ & Hp & Hnz). rewrite val_to_of_loc in Hp. injection Hp as ->.
        intros Heq. rewrite Heq in Hnz. done. }
      rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. by_def_jump. by iApply ("Hreturn" with "Ha Hm Hnext").
    - rewrite /borrowed val_to_of_loc in Hp. injection Hp as ->.
      rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. by_def_jump. wps_bind.
      iSpecialize ("Hnext" $! a with "[//] Ha").
      iApply (wp_wand with "Hnext"). iIntros (r) "[Ha Hnext]".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      by iApply ("Hreturn" with "Ha Hm Hnext").
  Qed.


  Theorem wp_found_module_client client api errors search env h cls w def R x :
    find_module model (ByDefinition def) cls w = Some x ->
    fntbl_entry client (impl_client_type_module_by_def api) -∗
    fntbl_entry api (by_def_impl errors search) -∗
    fntbl_entry search (search_body env) -∗ search_helpers env -∗ valid_pointer R def -∗ R -∗
    search_fields model w live address def R h cls -∗
    WP call_pair client h def {{ r, ⌜borrowed live address w (Some x) r⌝ ∗ R ∗
      search_fields model w live address def R h cls }}.
  Proof.
    iIntros (Hfound) "Hclient Hapi Hsearch Hhelpers Hdef HR Hfields".
    iApply (wp_forward_pair with "Hclient").
    iApply (wp_module_by_def_at _ _ _ _ h cls w def R _
      with "Hapi Hsearch Hhelpers Hdef HR Hfields").
    iIntros (p Hp) "HR Hfields". rewrite Hfound in Hp |- *. by iFrame.
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable definition_ref : loc -> iProp Σ.

  (* R keeps definition pointers alive while the implementation compares
     them. The field permissions return before the diagnostic call. *)
  Definition search_access : iProp Σ :=
    (□ ∀ h cls w def, ⌜usable model w cls⌝ -∗ receiver h cls -∗ definition_ref def -∗
      runtime w None -∗ ∃ R, valid_pointer R def ∗ R ∗
        search_fields model w live address def R h cls ∗
        (R -∗ search_fields model w live address def R h cls -∗
          receiver h cls ∗ definition_ref def ∗ runtime w None))%I.

  Theorem wp_PyType_GetModuleByDef api errors search env :
    fntbl_entry api (by_def_impl errors search) -∗
    fntbl_entry search (search_body env) -∗ search_helpers env -∗ search_access -∗
    module_error_spec model runtime receiver errors UnmatchedDefinition -∗
    by_def_api model runtime receiver live address definition_ref api.
  Proof.
    iIntros "#Hapi #Hsearch #Hhelpers #Haccess #Herror !>" ([h d] [cls def] w Hcls)
      "(Hh & %Heq & Hd) Hw".
    change (d = def) in Heq. subst d. change (usable model w cls) in Hcls.
    iDestruct ("Haccess" $! h cls w def with "[//] Hh Hd Hw") as (R) "(#Hdef & HR & Hfields & Hclose)".
    iApply (wp_module_by_def_at _ _ _ _ h cls w def R _
      with "Hapi Hsearch Hhelpers Hdef HR Hfields").
    iIntros (p Hp) "HR Hfields".
    iDestruct ("Hclose" with "HR Hfields") as "(Hh & Hd & Hw)".
    destruct (find_module model (ByDefinition def) cls w) as [x|] eqn:Hfound.
    - iSplitL "Hh Hd"; first by iFrame. iExists (Returned x), w.
      iSplit; first by iPureIntro; rewrite /type_module Hfound. by iFrame.
    - iIntros (a Ha) "Ha".
      have Hproblem : module_problem_at model UnmatchedDefinition w cls by exists def.
      iPoseProof (wp_module_error _ _ _ _ _ _ _ _ _ Ha Hcls Hproblem
        with "Herror Ha Hh Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
      iDestruct "Hpost" as (e after He) "(Ha & Hh & Hw)". iFrame "Ha".
      iSplitL "Hh Hd"; first by iFrame. iExists (Raised e), after.
      iSplit; first by iPureIntro; rewrite /type_module Hfound; exists e. by iFrame.
  Qed.

  Theorem wp_by_def_client client api errors search env :
    fntbl_entry client (impl_client_type_module_by_def api) -∗
    fntbl_entry api (by_def_impl errors search) -∗
    fntbl_entry search (search_body env) -∗ search_helpers env -∗ search_access -∗
    module_error_spec model runtime receiver errors UnmatchedDefinition -∗
    by_def_api model runtime receiver live address definition_ref client.
  Proof.
    iIntros "Hclient Hapi Hsearch Hhelpers Haccess Herror".
    iApply (wp_type_by_def with "Hclient").
    by iApply (wp_PyType_GetModuleByDef with "Hapi Hsearch Hhelpers Haccess Herror").
  Qed.
End Lookup.
