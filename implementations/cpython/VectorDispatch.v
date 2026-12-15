From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Reference VectorCount.
From SnakeEyes.CPython Require Import Fields Probe BufferMethods CheckCallFrame CheckCall
  VectorCountCode VectorCount VectorFields VectorFunction VectorDispatchFrame VectorPaths.

Local Open Scope string_scope.

Section Dispatch.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : vector_symbols.
  Variable t : loc.

  Definition vd_entries : iProp Σ :=
    (fntbl_entry (vc_dispatch env) (vector_dispatch_body env) ∗
      vector_inline_entries env ∗ fntbl_entry (vc_count env) impl__PyVectorcall_NARGS ∗
      check_spec runtime owned t (vc_check env))%I.

  Lemma link_vector_dispatch class checker typ :
    fntbl_entry (vc_dispatch env) (vector_dispatch_body env) -∗
    vector_inline_entries env -∗ fntbl_entry (vc_count env) impl__PyVectorcall_NARGS -∗
    fntbl_entry (vc_check env) (check_body checker) -∗
    check_entries runtime class checker t typ -∗ check_live runtime owned -∗ vd_entries.
  Proof.
    iIntros "$ $ $ Hfn Hentries Hlive".
    by iApply (wp__Py_CheckFunctionResult with "Hfn Hentries Hlive").
  Qed.

  (* Return every borrowed field before invoking the selected callback.
     A callback is free to change the class or vectorcall pointer. *)
  Definition vd_access p args v raw names (Φ : val -> iProp Σ) : iProp Σ :=
    (∃ target info, vector_fields p target info ∗
      (vector_fields p target info -∗ vd_path runtime owned env t p args v raw names target Φ))%I.

  Theorem wp__PyObject_VectorcallTstate p args v raw names (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some raw -> vd_entries -∗ vd_access p args v raw names Φ -∗
    WP vector_invoke (vc_dispatch env) t p args v names {{ Φ }}.
  Proof.
    iIntros (Hv) "(#Hfn & #Hinline & #Hcount & #Hcheck) Haccess".
    iPoseProof (wp_PyVectorcall_NARGS_inline with "Hcount") as "#Hmask".
    iDestruct "Haccess" as (target info) "[Hview Hclose]".
    iApply (wp_vd_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f Hl) "Ht Hargs (Hr & Hn & Hf)".
    have [_ [[Hp _] _]] := Hl. iDestruct "Hargs" as "(Hp & Ha & Hc & Hk)".
    vd_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
    iPoseProof (read_vector_fields env p target info with "Hinline") as "#Hread".
    iApply ("Hread" with "Hview"). iIntros "Hview".
    iDestruct ("Hclose" with "Hview") as "Hpath".
    iApply (wps_store _ _ _ PtrOp with "Hf"); first apply val_of_loc_n_length.
    iIntros (Hf) "Hf". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf". destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply (wps_vd_direct _ _ _ _ _ _ _ _ _ _ _ _ Hl Hv with
        "Hcheck Hpath Ht [$Hp $Ha $Hc $Hk] Hr Hn Hf").
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
      by iApply (wps_vd_fallback _ _ _ _ _ _ _ _ _ _ _ Hl Hv with
        "Hmask Hpath Ht [$Hp $Ha $Hc $Hk] [$Hr $Hn $Hf]").
  Qed.
End Dispatch.
