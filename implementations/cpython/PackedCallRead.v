From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe TruthOps BufferMethods VectorFields
  VectorDispatchFrame BoundVector PackedCallFrame PackedCallError.

Local Open Scope string_scope.

Section Read.
  Context `{!refinedcG Σ}.

  Definition pk_route e t p a k (target : option addr) (Φ : val -> iProp Σ) :=
    match target with
    | Some fn => (WP bc_vector_call (pk_invoke e) t (fn_loc fn) p a k {{ Φ }})%I
    | None => pk_error e t p Φ
    end.

  Lemma wps_pk_copy env e f t p a k v off target q Φ :
    pk_layout f -> has_layout_loc (pk_offset f) (it_layout i64) ->
    val_to_Z v i64 = Some off ->
    fntbl_entry (vc_type env) VectorCallCode.impl_Py_TYPE -∗ copy_word (vc_copy env) -∗
    pk_params f p a k -∗ pk_vector f ↦|void*| -∗ pk_thread f ↦ val_of_loc t -∗
    pk_offset f ↦ v -∗ vector_word p off target q -∗
    (vector_word p off target q -∗ pk_route e t p a k target Φ) -∗
    WPs Goto "#1" {{ pk_blocks env e f, pk_post f Φ }}.
  Proof.
    iIntros (Hl Hd Hv) "#Htype #Hcopy (Hp & Ha & Hk) Hfn Ht Hd Hword Hclose".
    pose proof Hl as (Hp & Ha & Hk & Hg & Ht).
    vd_jump. wps_bind.
    iApply (wp_vector_copy _ _ _ _ _ _ _ target q _ Hp Hd Hv with "Hcopy Hp Hfn Hd Hword").
    iIntros (r) "Hp Hfn Hd Hword". iApply wps_exprs. iApply step_fupd_intro; first done.
    iNext. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hg with "Hfn"). iIntros "Hfn".
    iDestruct ("Hclose" with "Hword") as "Hnext".
    destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. vd_jump. vd_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_ptr_local _ _ _ Hg with "Hfn"). iIntros "Hfn".
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
      iApply (wp_wand with "Hnext"). iIntros (res) "Hout".
      iApply wps_return.
      iPoseProof (forget_pointer _ _ Hg with "Hfn") as "Hfn".
      by iApply (pk_close f t p a k Φ _ Hl with "[$Hp $Ha $Hk] Hfn Ht Hd Hout").
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. vd_jump.
      iPoseProof (forget_pointer _ _ Hg with "Hfn") as "Hfn".
      by iApply (wps_pk_error _ _ _ _ _ _ _ _ Hl with "Htype [$Hp $Ha $Hk] Hfn Ht Hd Hnext").
  Qed.
End Read.
