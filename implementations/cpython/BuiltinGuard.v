From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef.
From SnakeEyes.CAPI Require Import Stack Branch MethodDef.
From SnakeEyes.CPython Require Import BufferMethods CFunctionCode CFunctionFields
  VectorDispatchFrame BuiltinVectorFrame BuiltinEnter BuiltinArity.

Local Open Scope string_scope.

Section Guard.
  Context `{!refinedcG Σ} {W E Fn : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable entered : iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable t : loc.

  Definition bv_guard_entries : iProp Σ :=
    (fntbl_entry (bv_enter env) (bv_enter_body env) ∗
      fntbl_entry (bv_get_code env) impl_PyCFunction_GET_FUNCTION ∗
      bv_recursion check runtime nested entered env t)%I.

  Lemma wps_bv_guard one f p ml d fn w Φ :
    bf_layout f -> address (method_code d) = fn_loc fn ->
    bv_guard_entries -∗ method_pointer p ml -∗ method_entry N address code ml d -∗
    runtime w None -∗ va_obj (bf_base f) ↦ val_of_loc p -∗ bf_thread f ↦ val_of_loc t -∗
    bf_meth f ↦|void*| -∗
    ((∀ e after, ⌜check w (Raised e) after⌝ -∗ method_pointer p ml -∗ runtime after (Some e) -∗
      va_obj (bf_base f) ↦ val_of_loc p -∗ bf_thread f ↦|void*| -∗ bf_meth f ↦|void*| -∗
      Φ (val_of_loc NULL_loc)) ∧
     (∀ mid, ⌜check w (Returned tt) mid⌝ -∗ method_pointer p ml -∗ entered -∗ nested mid None -∗
      va_obj (bf_base f) ↦ val_of_loc p -∗ bf_thread f ↦ val_of_loc t -∗
      bf_meth f ↦ val_of_loc (fn_loc fn) -∗ WPs Goto "#3" {{ bf_blocks env one f, Φ }})) -∗
    WPs Goto "#10" {{ bf_blocks env one f, Φ }}.
  Proof.
    iIntros (((Hp & _) & _ & _ & _ & _ & Ht) Hfn)
      "(Henter & Hget & Hguard) Hml Hentry Hw Hp Ht Hm Hnext".
    bv_jump. bv_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iPoseProof (wp_cfunction_enter_call with "Henter Hget Hguard Hml Hentry Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hml Hentry]".
    iDestruct "Hentry" as "[[-> Hfailure]|[-> Hsuccess]]".
    - iDestruct "Hfailure" as (e after Herror) "Hw". iDestruct "Hnext" as "[Hfail _]".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      bv_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      by iApply ("Hfail" with "[] Hml Hw Hp Ht Hm").
    - iDestruct "Hsuccess" as (mid Hcheck) "[Htoken Hw]". iDestruct "Hnext" as "[_ Hbody]".
      rewrite Hfn. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_pointer_null with "[]"); first by rewrite /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (fn_loc fn = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      bv_jump. by iApply ("Hbody" with "[] Hml Htoken Hw Hp Ht Hm").
  Qed.
End Guard.
