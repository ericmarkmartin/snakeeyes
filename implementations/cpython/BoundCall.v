From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Forward.
From SnakeEyes.CPython Require Import Fields Probe TruthOps VectorCallCode VectorFields
  VectorFunction VectorDispatchFrame VectorDictFrame BoundCallFrame BoundVector.

Local Open Scope string_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Variable mt : MakeTpCallFrame.mt_symbols.
  Variable dict : dict_symbols.
  Variable vector : loc.

  Definition bc_entries env api :=
    (fntbl_entry api (bc_body mt dict vector) ∗
      fntbl_entry (vk_function dict) (impl_PyVectorcall_Function (vc_inline env)) ∗
      vector_inline_entries env)%I.

  Definition bc_fallback t p a k Φ :=
    (∀ f, ⌜bc_layout f⌝ -∗ bc_params f t p a k -∗ bc_vars f -∗
      WPs Goto "#2" {{ bc_blocks mt dict vector f, bc_post f Φ }})%I.

  Definition bc_branch t p a k (target : option addr) (Φ : val -> iProp Σ) :=
    match target with
    | Some fn => (WP bc_vector_call vector t (fn_loc fn) p a k {{ Φ }})%I
    | None => bc_fallback t p a k Φ
    end.

  (* Return the exact type and vector-field shares before invoking
     either target. A callback may change the object's class. *)
  Definition bc_access t p a k Φ :=
    (∃ target info, vector_fields p target info ∗
      (vector_fields p target info -∗ bc_branch t p a k target Φ))%I.

  Lemma wp__PyObject_Call env api t p a k (Φ : val -> iProp Σ) :
    bc_entries env api -∗ bc_access t p a k Φ -∗
    WP bc_call api t p a k {{ Φ }}.
  Proof.
    iIntros "(Hentry & #Hpublic & #Hinline) (%target & %info & Hfields & Hclose)".
    iApply (wp_bc_frame with "Hentry").
    iIntros (f Hl) "(Ht & Hp & Ha & Hk) (Hr & Hslot & Hfunc)".
    pose proof Hl as (Ht & Hp & Ha & Hk).
    vd_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_forward [("callable", PtrOp)] (vk_function dict) (vc_inline env)
      [val_of_loc p] with "Hpublic"); [check_forwarder|check_arguments|].
    iPoseProof (read_vector_fields env p target info with "Hinline") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields".
    iDestruct ("Hclose" with "Hfields") as "Hnext".
    iApply (wps_store _ _ _ PtrOp with "Hfunc"); first apply val_of_loc_n_length.
    iIntros (Hfunc) "Hfunc". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hfunc with "Hfunc"). iIntros "Hfunc".
    iApply (wp_not_null with "[]").
    { destruct target as [g|]; [by rewrite /pointer /wp_if_precond /fn_loc|iApply wp_if_precond_null]. }
    destruct target as [fn|].
    - rewrite (bool_decide_true (pointer (Some fn) <> NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      vd_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_ptr_local _ _ _ Hfunc with "Hfunc"). iIntros "Hfunc".
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
      iPoseProof (forget_pointer _ _ Hfunc with "Hfunc") as "Hfunc".
      iPoseProof (bc_forget f t p a k Hl with "[$Ht $Hp $Ha $Hk]") as "Hargs".
      iApply (wp_wand with "Hnext"). iIntros (v) "Hout". iApply wps_return. by iFrame.
    - rewrite (bool_decide_false (pointer None <> NULL_loc)); last by intros H; apply H.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iPoseProof (forget_pointer _ _ Hfunc with "Hfunc") as "Hfunc".
      by iApply ("Hnext" $! f with "[] [$Ht $Hp $Ha $Hk] [$Hr $Hslot $Hfunc]").
  Qed.
End Dispatch.
