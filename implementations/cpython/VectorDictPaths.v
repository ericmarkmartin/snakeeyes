From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import Stack Reference VectorCount.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers CheckCallFrame CheckCall
  BufferMethods VectorFields VectorDispatchFrame VectorPaths VectorDictFrame.

Local Open Scope string_scope.

Section Paths.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : vector_symbols.
  Variable e : dict_symbols.

  (* The fallback uses the count already masked by the caller. *)
  Lemma wps_vk_fallback f extra t p args v raw n Φ :
    vd_layout f -> val_to_Z v u64 = Some raw -> val_to_Z n i64 = Some (nargs raw) ->
    vd_path runtime owned env t p args v raw NULL_loc None Φ -∗
    vd_thread f ↦ val_of_loc t -∗ va_args (vd_args f) p args v NULL_loc -∗
    vd_res f ↦|void*| -∗ vd_size f ↦ n -∗ vd_target f ↦|void*| -∗ vk_unused extra -∗
    WPs Goto "#8" {{ vk_blocks env e f extra, vk_post f extra Φ }}.
  Proof.
    iIntros ((Ht & Hl & _ & Hsize & _) Hv Hn) "Hpath Ht Hargs Hr Hn Hf Hextra".
    have [Hp [Ha [Hc Hk]]] := Hl.
    iDestruct "Hargs" as "(Hp & Ha & Hc & Hk)".
    vd_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hsize Hn with "Hn"). iIntros "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_int _ _ _ _ Hsize Hn with "Hn") as "Hn".
    iPoseProof (va_forget _ p args _ _ NULL_loc Hl Hv with "[$Hp $Ha $Hc $Hk]") as "Hargs".
    iApply (wp_wand with "(Hpath [])"); first done. iIntros (r) "Hpost".
    iApply wps_return. by iFrame.
  Qed.

  (* A null keyword pointer short-circuits the size test. The raw
     flags word is preserved through this direct vectorcall. *)
  Lemma wps_vk_direct f extra t p args v raw fn Φ :
    vd_layout f -> val_to_Z v u64 = Some raw ->
    check_spec runtime owned t (vc_check env) -∗
    vd_path runtime owned env t p args v raw NULL_loc (Some fn) Φ -∗
    vd_thread f ↦ val_of_loc t -∗ va_args (vd_args f) p args v NULL_loc -∗
    vd_res f ↦|void*| -∗ vd_size f ↦|it_layout i64| -∗ vd_target f ↦ val_of_loc (fn_loc fn) -∗
    vk_unused extra -∗ WPs Goto "#9" {{ vk_blocks env e f extra, vk_post f extra Φ }}.
  Proof.
    iIntros ((Ht & Hl & _ & _ & Hf) Hv) "#Hcheck Hpath Ht Hargs Hr Hn Hf Hextra".
    have [Hp [Ha [Hc Hk]]] := Hl.
    iDestruct "Hargs" as "(Hp & Ha & Hc & Hk)".
    vd_jump. vd_jump. wps_bind. wp_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    wp_bind. iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
    rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
    iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    vd_jump. wps_bind. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
    iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply @wp_value.
    iApply (wp_wand with "Hpath"). iIntros (r) "Hpost".
    iDestruct "Hpost" as (out after) "[Hnew Hnext]".
    iDestruct (result_is_pointer with "Hnew") as %[z Hz].
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length r (ex_intro _ _ Hz)).
    iIntros (Hr) "Hr". vd_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_reference_load _ _ _ _ Hr Hz with "Hr"). iIntros "Hr". iApply @wp_value.
    iPoseProof (forget_reference _ _ _ Hr Hz with "Hr") as "Hr".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (va_forget _ p args _ _ NULL_loc Hl Hv with "[$Hp $Ha $Hc $Hk]") as "Hargs".
    iApply (wp_wand with "(Hcheck Hnew)"). iIntros (result) "[-> Hnew]".
    iApply wps_return. iFrame. by iApply "Hnext".
  Qed.
End Paths.
