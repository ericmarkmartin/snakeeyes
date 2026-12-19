From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ternary Branch.
From SnakeEyes.CPython Require Import Fields BufferMethods IndexError MethodDispatch
  SlotTpCallCode SlotTpCallFrame SlotTpCallInvoke.

Local Open Scope string_scope.

Definition st_lookup_expr e f :=
  Call (Val (st_lookup e))
    [(use{PtrOp} (Val (st_self f)))%E; AddrOf (st_name_expr (st_runtime e));
     AddrOf (Val (st_unbound f))].

Definition st_null_test f :=
  (if{IntOp i32, Some "#1"}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (st_method f))) (Val NULL_loc)
     then Goto "#5" else Goto "#6")%E.

Section Slot.
  Context `{!refinedcG Σ}.

  Lemma wp_st_lookup e f p (Φ : val -> iProp Σ) :
    st_layout f ->
    loc_in_bounds (st_runtime e) (ly_size struct_runtime) -∗ st_self f ↦ val_of_loc p -∗
    (st_self f ↦ val_of_loc p -∗
      WP lookup_method (st_lookup e) p (st_name (st_runtime e)) (st_unbound f) {{ Φ }}) -∗
    WP st_lookup_expr e f {{ Φ }}.
  Proof.
    iIntros ((Ha & _)) "#Hrt Ha Hnext".
    rewrite /st_lookup_expr /AddrOf. iApply wp_call_bind. iApply @wp_value.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (st_read_name with "Hrt") as "#Hname".
    iApply "Hname". iIntros "_". iApply @wp_value. by iApply "Hnext".
  Qed.

  (* A failed lookup need not initialize the flag. The caller never
     reads it, never calls a null method and never releases one. *)
  Definition st_ready e t p a k u (Φ : val -> iProp Σ) v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ u ↦|it_layout i32| ∗ Φ v) ∨
     (∃ m unbound, ⌜v = val_of_loc m⌝ ∗ loc_in_bounds m 0 ∗
       u ↦ i2v (bool_to_Z unbound) i32 ∗ st_application e unbound t m p a k Φ))%I.

  Definition st_service e t p a k Φ :=
    (∀ u, u ↦|it_layout i32| -∗
      WP lookup_method (st_lookup e) p (st_name (st_runtime e)) u
        {{ st_ready e t p a k u Φ }})%I.

  Definition st_entries e api :=
    (fntbl_entry api (st_body e) ∗ loc_in_bounds (st_runtime e) (ly_size struct_runtime))%I.

  (* The slot saves the current thread before special-method lookup.
     The selected operation runs in the post-lookup world. *)
  Theorem wp_slot_tp_call e api p a k (Φ : val -> iProp Σ) :
    st_entries e api -∗
    WP Call (Val (st_get e)) [] {{ v, ∃ t, ⌜v = val_of_loc t⌝ ∗ st_service e t p a k Φ }} -∗
    WP call_three api p (val_of_loc a) k {{ Φ }}.
  Proof.
    iIntros "[Hapi #Hrt] Hget". iApply (wp_st_frame with "Hapi").
    iIntros (f Hl) "(Hp & Ha & Hk) Hr Hm Ht Hu".
    iApply (wps_goto _ _ _ (Val (st_thread f) <-{PtrOp} Call (Val (st_get e)) [];
                           Val (st_method f) <-{PtrOp} st_lookup_expr e f;
                           st_null_test f)%E); [reflexivity|iNext].
    wps_bind. iApply (wp_wand with "Hget"). iIntros (v) "H".
    iDestruct "H" as (t ->) "Hservice".
    iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
    iIntros (Ht) "Ht".
    wps_bind. iApply (wp_st_lookup _ _ _ _ Hl with "Hrt Hp"). iIntros "Hp".
    iApply (wp_wand with "(Hservice Hu)"). iIntros (v) "H".
    iAssert (⌜has_layout_val v void*⌝)%I as %Hv.
    { iDestruct "H" as "[[-> _]|H]"; first by iPureIntro; apply val_of_loc_n_length.
      iDestruct "H" as (m b ->) "_". iPureIntro. apply val_of_loc_n_length. }
    iApply (wps_store _ _ _ PtrOp with "Hm"); first done.
    iIntros (Hm) "Hm". rewrite /st_null_test. wps_bind. iApply wp_left_operand.
    iDestruct "H" as "[(-> & Hu & Hout)|H]".
    - iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      st_jump. iApply wps_return.
      iPoseProof (st_forget _ p a k Hl with "[$Hp $Ha $Hk]") as "Hparams".
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht". by iFrame.
    - iDestruct "H" as (m b ->) "(#Hbounds & Hu & Hcall)".
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_test_nonnull with "Hbounds").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. st_jump.
      by iApply (wps_st_invoke _ _ _ _ _ _ _ _ _ Hl Ht Hm with
        "[$Hp $Ha $Hk] Ht Hm Hu Hr Hcall").
  Qed.
End Slot.
