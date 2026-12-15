From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef.
From SnakeEyes.CAPI Require Import Binary Stack Branch MethodDef PointerArray Reference.
From SnakeEyes.CPython Require Import Fields RecursiveCall CFunctionCode CFunctionFields
  VectorDispatchFrame BuiltinVectorFrame.

Local Open Scope string_scope.

Definition bv_actual (one : bool) (x : loc) := if one then x else NULL_loc.
Definition bv_self {Fn} (d : method_def Fn) (self : loc) :=
  if static_method (method_flags d) then NULL_loc else self.

Definition bv_actual_expr (one : bool) (a : loc) : expr :=
  if one then
    (use{PtrOp} ((!{PtrOp} (Val a)) at_offset{void*, PtrOp, IntOp i32} (i2v 0 i32)))%E
  else Val NULL_loc.

Definition bv_invocation env one f :=
  (Call (use{PtrOp} (Val (bf_meth f)))
    [@{expr} Call (Val (bv_get_self env))
       [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val (va_obj (bf_base f)))) ];
     bv_actual_expr one (va_array (bf_base f)) ])%E.

Definition bv_call_block env one f :=
  (Val (bf_result f) <-{PtrOp} bv_invocation env one f;
   expr: (Call (Val (bv_leave env)) [@{expr} use{PtrOp} (Val (bf_thread f)) ]);
   Return (use{PtrOp} (Val (bf_result f))))%E.

Section Call.
  Context `{!refinedcG Σ}.

  Definition bv_array (one : bool) args share x : iProp Σ :=
    if one then pointer_array args share [x] else emp%I.

  Lemma wp_bv_actual one a args share x (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc args -∗ bv_array one args share x -∗
    (a ↦ val_of_loc args -∗ bv_array one args share x -∗ Φ (val_of_loc (bv_actual one x))) -∗
    WP bv_actual_expr one a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha Harray Hnext". destruct one; last first.
    { rewrite /bv_actual_expr. iApply @wp_value. by iApply ("Hnext" with "Ha Harray"). }
    rewrite /bv_actual_expr /bv_actual /bv_array.
    iDestruct "Harray" as "(%Hs & Hx & _)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hx") as "#Hbounds".
    wp_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_ptr_offset _ _ args _ _ 0); [apply val_to_of_loc|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0.
    iApply (wp_deref with "Hx"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hx". rewrite mem_cast_id_loc.
    iApply ("Hnext" with "Ha [Hx]"). by rewrite /bv_array /=; iFrame.
  Qed.

  Context {W E O Fn : Type}.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable entered : iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable t : loc.

  Lemma wps_bv_invoke one f p args share x ml d self fn (action : effect W O E)
      mid (R : iProp Σ) Φ :
    bf_layout f ->
    fntbl_entry (bv_get_self env) impl_PyCFunction_GET_SELF -∗
    recursion_leave runtime nested entered (bv_leave env) t -∗ entered -∗
    method_pointer p ml -∗ method_entry N address code ml d -∗ visible_self p d self -∗
    bv_array one args share x -∗ va_obj (bf_base f) ↦ val_of_loc p -∗
    va_array (bf_base f) ↦ val_of_loc args -∗
    bf_meth f ↦ val_of_loc (fn_loc fn) -∗ bf_result f ↦|void*| -∗ bf_thread f ↦ val_of_loc t -∗
    WP call_pair (fn_loc fn) (bv_self d self) (bv_actual one x)
      {{ v, R ∗ object_post nested owned (action mid) v }} -∗
    (∀ v, method_pointer p ml -∗ visible_self p d self -∗ bv_array one args share x -∗
      va_obj (bf_base f) ↦ val_of_loc p -∗ va_array (bf_base f) ↦ val_of_loc args -∗
      bf_meth f ↦|void*| -∗ bf_result f ↦|void*| -∗ bf_thread f ↦|void*| -∗
      R -∗ object_post runtime owned (action mid) v -∗ Φ v) -∗
    WPs Goto "#3" {{ bf_blocks env one f, Φ }}.
  Proof.
    iIntros (((Hp & Ha & _) & _ & _ & _ & Hm & Ht))
      "Hself Hleave Htoken Hml Hentry Hfield Harray Hp Ha Hm Hr Ht Hcall Hnext".
    iApply (wps_goto _ _ _ (bv_call_block env one f)); first by destruct one.
    iNext. rewrite /bv_call_block /bv_invocation. wps_bind. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm". simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ p Hp) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast". iApply ("Hcast" with "Hp"). iIntros "Hp".
    iPoseProof (wp_PyCFunction_GET_SELF with "Hself Hml Hentry Hfield") as "Hself".
    iApply (wp_wand with "Hself"). iIntros (s) "(-> & Hml & Hfield)".
    iApply (wp_bv_actual _ _ _ _ _ _ Ha with "Ha Harray"). iIntros "Ha Harray".
    iApply (wp_wand with "Hcall"). iIntros (v) "[HR Hpost]".
    iDestruct "Hpost" as (out after Hrun) "Hnew".
    iApply (wps_recursive_return _ _ _ _ _ _ _ _ _ _ _ _ _ Ht
      with "Hleave Htoken Hnew Hr Ht").
    iIntros "Hr Ht Hnew". iApply ("Hnext" with "Hml Hfield Harray Hp Ha Hm Hr Ht HR").
    iExists out, after. by iFrame.
  Qed.
End Call.
