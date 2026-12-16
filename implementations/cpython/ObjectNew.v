From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit TypeInfo.
From SnakeEyes.CAPI Require Import Unary Indexed Memory ObjectInit.
From SnakeEyes.CPython Require Import MemoryGC InitFrame InitVar GCNewCode GCType
  GenericCode GenericSize GCNewVarStorage ObjectNewBody ObjectNewMemory.

Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Q : loc -> iProp Σ).

  Definition fixed_new_entries e api :=
    (fntbl_entry api (object_new_body e) ∗
      fntbl_entry (on_size e) GCNewCode.impl__PyObject_SIZE ∗ init_entries (on_init e) None)%I.

  Definition variable_new_entries e api i :=
    (fntbl_entry api (object_new_var_body e) ∗
      fntbl_entry (on_size e) GenericCode.impl__PyObject_VAR_SIZE ∗ init_entries (on_init e) i)%I.

  Theorem wp__PyObject_New e api t size Q :
    16 ≤ size -> size ∈ u64 ->
    fixed_new_entries e api -∗ malloc_api (aligned_ticket token) ObjectDomain (on_malloc e) -∗
    basic_size t size -∗ (basic_size t size -∗ new_block_paths token e t None size Q) -∗
    WP call_ptr api t {{ object_new_post Q }}.
  Proof.
    iIntros (Hmin Hsize) "(Hfn & Hsize & Hinit) Hmalloc Hfield Hnext".
    iApply (wp_fixed_request with "Hfn").
    iPoseProof (wp__PyObject_SIZE _ _ _ Hsize with "Hsize Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hfield]".
    by iApply (object_malloc_request token e t None size Q v ltac:(done) Hmin Hv
      with "Hinit Hmalloc (Hnext Hfield)").
  Qed.

  (* Unlike the generic allocator this path does not add a spare item.
     The allocation includes padding to the next pointer boundary. *)
  Theorem wp__PyObject_NewVar e api t v n l Q :
    val_to_Z v i64 = Some n -> variable_fits l n -> 24 ≤ extent l n ->
    variable_new_entries e api (Some (v,n)) -∗
    malloc_api (aligned_ticket token) ObjectDomain (on_malloc e) -∗
    instance_extent t l -∗
    (instance_extent t l -∗ new_block_paths token e t (Some (v,n)) (padded 8 (extent l n)) Q) -∗
    WP call_index api t v {{ object_new_post Q }}.
  Proof.
    iIntros (Hv Hfit Hmin) "(Hfn & Hsize & Hinit) Hmalloc Hfield Hnext".
    iApply (wp_variable_request _ _ _ _ _ _ Hv with "Hfn").
    destruct (variable_extent_bounds _ _ (val_to_Z_in_range _ _ _ Hv) Hfit)
      as (Hn & Hb & Hp & He).
    iPoseProof (wp_variable_extent _ _ _ _ _ Hv Hn Hb (proj1 (proj2 (proj2 Hfit))) Hp He
      with "Hsize Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (size) "[%Hsize Hfield]".
    have Hhead : 24 ≤ padded 8 (extent l n).
    { eapply Z.le_trans; first exact Hmin. apply padded_bounds. done. }
    by iApply (object_malloc_request token e t (Some (v,n)) (padded 8 (extent l n)) Q size Hv Hhead Hsize
      with "Hinit Hmalloc (Hnext Hfield)").
  Qed.
End Allocation.
