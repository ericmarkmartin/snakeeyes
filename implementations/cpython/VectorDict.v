From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Reference VectorCount.
From SnakeEyes.CPython Require Import Fields Probe BufferMethods CheckCallFrame CheckCall
  VectorCallCode VectorCountCode VectorCount VectorFields VectorFunction VectorDispatchFrame VectorPaths
  VectorDispatch VectorDictFrame VectorDictPaths.

Local Open Scope string_scope.

Section Dispatch.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : vector_symbols.
  Variable t : loc.

  Variable e : dict_symbols.

  Definition vk_entries api : iProp Σ :=
    (fntbl_entry api (vk_body env e) ∗
      fntbl_entry (vk_function e) (impl_PyVectorcall_Function (vc_inline env)) ∗
      vector_inline_entries env ∗ fntbl_entry (vc_count env) impl__PyVectorcall_NARGS ∗
      check_spec runtime owned t (vc_check env))%I.

  (* The positional profile reuses the exact same field loan,
     callback and fallback rules as _PyObject_VectorcallTstate.
     A non-null keyword dictionary requires separate handling. *)
  Theorem wp__PyObject_VectorcallDictTstate api p args v raw (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some raw -> vk_entries api -∗
    vd_access runtime owned env t p args v raw NULL_loc Φ -∗
    WP vector_invoke api t p args v NULL_loc {{ Φ }}.
  Proof.
    iIntros (Hv) "(#Hfn & #Hpublic & #Hinline & #Hcount & #Hcheck) Haccess".
    iPoseProof (wp_PyVectorcall_NARGS_inline with "Hcount") as "#Hmask".
    iDestruct "Haccess" as (target info) "[Hview Hclose]".
    iApply (wp_vk_frame _ _ _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f extra Hl) "Ht Hargs (Hr & Hn & Hf) Hextra".
    have [_ [[Hp [_ [Hc _]]] _]] := Hl. iDestruct "Hargs" as "(Hp & Ha & Hc & Hk)".
    vd_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iPoseProof ("Hmask" $! v raw with "[]") as "Hmasked"; first done.
    iApply (wp_wand with "Hmasked"). iIntros (n Hn).
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hn).
    iIntros (Hsize) "Hn". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_forward [("callable", PtrOp)] (vk_function e) (vc_inline env)
      [val_of_loc p] with "Hpublic"); [check_forwarder|check_arguments|].
    iPoseProof (read_vector_fields env p target info with "Hinline") as "#Hread".
    iApply ("Hread" with "Hview"). iIntros "Hview".
    iDestruct ("Hclose" with "Hview") as "Hpath".
    iApply (wps_store _ _ _ PtrOp with "Hf"); first apply val_of_loc_n_length.
    iIntros (Hf) "Hf". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf". destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iPoseProof (forget_int _ _ _ _ Hsize Hn with "Hn") as "Hn".
      by iApply (wps_vk_direct runtime owned env e f extra t p args v raw fn Φ Hl Hv with
        "Hcheck Hpath Ht [$Hp $Ha $Hc $Hk] Hr Hn Hf Hextra").
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
      by iApply (wps_vk_fallback runtime owned env e f extra t p args v raw n Φ Hl Hv Hn with
        "Hpath Ht [$Hp $Ha $Hc $Hk] Hr Hn Hf Hextra").
  Qed.
End Dispatch.
