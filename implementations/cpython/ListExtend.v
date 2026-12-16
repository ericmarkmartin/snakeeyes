From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  IndexedFrame ListRepeatSlot ListConcatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record extend_env := ExtendEnv {
  ex_items : loc; ex_keys : loc; ex_values : loc; ex_dict : loc; ex_frozen : loc;
  ex_list : loc; ex_set : loc; ex_tuple : loc; ex_type : loc;
  ex_dict_extend : loc; ex_items_extend : loc; ex_iter : loc;
  ex_fast : loc; ex_set_extend : loc
}.

Definition extend_body e l :=
  impl__list_extend (ex_items e) (ex_keys e) (ex_values e) (ex_dict e) (ex_frozen e)
    (ex_list e) (ex_set e) (ex_tuple e) (ex_type e) (ex_dict_extend e)
    (ex_items_extend e) (ex_iter e) (ex_fast e) (ex_set_extend e) (rl_locked l).

Record extend_frame := ExtendFrame {
  ex_left : loc; ex_right : loc; ex_res : loc;
  ex_v : loc; ex_d : loc; ex_i : loc
}.

Definition extend_locals f := [ex_res f; ex_v f; ex_d f; ex_i f].
Definition extend_blocks e l f :=
  indexed_blocks (extend_body e l) "self" "iterable" (ex_left f) (ex_right f)
    (extend_locals f).

Ltac extend_jump :=
  iApply wps_goto; [rewrite /extend_blocks /indexed_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Extend.
  Context `{!refinedcG Σ}.

  Definition extend_cells f p q :=
    (ex_left f ↦ val_of_loc p ∗ ex_right f ↦ val_of_loc q ∗
     ex_res f ↦|it_layout i32| ∗ ex_v f ↦|void*| ∗ ex_d f ↦|void*| ∗ ex_i f ↦|void*|)%I.

  Definition extend_post e l f Φ :=
    pair_post (extend_body e l) (ex_left f) (ex_right f) (extend_locals f) Φ.

  Definition extend_status (Φ : val -> iProp Σ) v :=
    (⌜is_Some (val_to_Z v i32)⌝ ∗ Φ v)%I.

  Lemma repeat_to_status l p Φ source :
    WP source {{ repeat_status l p Φ }} -∗
    WP source {{ extend_status (repeat_status l p Φ) }}.
  Proof.
    iIntros "Hcall". iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iAssert (⌜is_Some (val_to_Z v i32)⌝)%I as %Hvalid.
    { iDestruct "Hv" as "[[%Hv _]|[%Hv _]]"; by iPureIntro; eexists. }
    by iFrame.
  Qed.

  Lemma wps_extend_finish e l f p q Φ v :
    has_layout_loc (ex_left f) void* -> has_layout_loc (ex_right f) void* ->
    extend_cells f p q -∗ extend_status Φ v -∗
    WPs (Val (ex_res f) <-{IntOp i32} Val v; Goto "#1")
      {{ extend_blocks e l f, extend_post e l f Φ }}.
  Proof.
    iIntros (Ha Hb) "(Ha & Hb & Hr & Hv' & Hd & Hi) [%Hv HΦ]". destruct Hv as [n Hv].
    iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hr) "Hr". extend_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hr Hv with "Hr") as "Hr".
    rewrite /extend_post /pair_post /indexed_locals /extend_locals /=. by iFrame.
  Qed.

  (* Equality is the first branch, before every subtype or iterator
     check. The borrowing predicate covers both arguments even if they
     refer to the same allocation. *)
  Lemma wp_extend_start e l api p q R Φ :
    fntbl_entry api (extend_body e l) -∗
    valid_pointer R p -∗ valid_pointer R q -∗ R -∗
    (∀ f, ⌜has_layout_loc (ex_left f) void*⌝ -∗ ⌜has_layout_loc (ex_right f) void*⌝ -∗
      extend_cells f p q -∗ R -∗
      WPs (if decide (p.2 = q.2) then Goto "#2" else Goto "#3")
        {{ extend_blocks e l f, extend_post e l f Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi #Hp #Hq HR Hnext".
    iApply (wp_pair_frame (extend_body e l) "self" "iterable" _ _ _ _ eq_refl eq_refl
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|r [|v [|d [|i [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hr & Hv & Hd & Hi & _)".
    iAssert (loc_in_bounds p 0) as "#Hbp". { iDestruct ("Hp" with "HR") as "[$ _]". }
    iAssert (loc_in_bounds q 0) as "#Hbq". { iDestruct ("Hq" with "HR") as "[$ _]". }
    indexed_jump. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first done.
    iIntros (Hr) "Hr". wps_bind. iApply wp_left_operand.
    iPoseProof (read_local a p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha". iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop with "Hbp Hbq");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hp" with "HR") as "[_ $]". }
    iSplit. { iDestruct ("Hq" with "HR") as "[_ $]". }
    iNext. iApply wps_if; first apply i2v_bool_Some.
    iPoseProof (forget_int r i32 (i2v (-1) i32) (-1) Hr eq_refl with "Hr") as "Hr".
    iSpecialize ("Hnext" $! (ExtendFrame a b r v d i) with "[] [] [Ha Hb Hr Hv Hd Hi] HR").
    { done. } { done. } { rewrite /extend_cells /=. by iFrame. }
    case_decide.
    - rewrite (bool_decide_true (p.2 = q.2)); last done. iExact "Hnext".
    - rewrite (bool_decide_false (p.2 = q.2)); last done. iExact "Hnext".
  Qed.

  Theorem wp_extend_self e l api p R Φ :
    fntbl_entry api (extend_body e l) -∗ valid_pointer R p -∗ R -∗
    (R -∗ WP call_index (rl_locked l) p (i2v 2 i64) {{ extend_status Φ }}) -∗
    WP call_pair api p p {{ Φ }}.
  Proof.
    iIntros "Hapi #Hp HR Hnext".
    iApply (wp_extend_start e l api p p R Φ with "Hapi Hp Hp HR").
    iIntros (f Ha Hb) "(Ha & Hb & Hrest) HR". case_decide; last done. extend_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_cast_int _ _ (i2v 2 i64) 2); [done|done|]. iNext.
    iSpecialize ("Hnext" with "HR"). iApply (wp_wand with "Hnext").
    iIntros (v) "Hv". by iApply (wps_extend_finish e l f p p Φ v Ha Hb
      with "[$Ha $Hb $Hrest] Hv").
  Qed.

  Local Lemma wps_extend_fast e l f p q Φ :
    has_layout_loc (ex_left f) void* -> has_layout_loc (ex_right f) void* ->
    extend_cells f p q -∗ WP call_pair (ex_fast e) p q {{ extend_status Φ }} -∗
    WPs (Val (ex_res f) <-{IntOp i32} Call (Val (ex_fast e))
      [(use{PtrOp} (Val (ex_left f)))%E; (use{PtrOp} (Val (ex_right f)))%E];
      Goto "#1") {{ extend_blocks e l f, extend_post e l f Φ }}.
  Proof.
    iIntros (Ha Hb) "(Ha & Hb & Hrest) Hcall".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    by iApply (wps_extend_finish e l f p q Φ v Ha Hb with "[$Ha $Hb $Hrest] Hv").
  Qed.

  Lemma read_extend_type api get a q t cls R :
    has_layout_loc a void* ->
    fntbl_entry get impl_Py_TYPE -∗ fntbl_entry api (impl_Py_IS_TYPE get) -∗
    valid_pointer R t -∗ valid_pointer R cls -∗
    reads_flag (a ↦ val_of_loc q ∗ object_type q t ∗ R)
      (Call (Val api)
        [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E; Val cls]) (same_type t cls).
  Proof.
    intros Ha. iIntros "#Hget #Hcheck #Ht #Hcls !>" (Φ) "[Ha Hstate] Hnext".
    iPoseProof (read_local a q Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_Py_IS_TYPE api get q t cls R
      with "Ht Hcls Hget Hcheck") as "#Hrun".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply ("Hrun" with "Hstate"). iIntros (v Hv) "Hstate".
    by iApply ("Hnext" with "[] [$Ha $Hstate]").
  Qed.

  Theorem wp_extend_exact e l api get p q t R Φ :
    p.2 ≠ q.2 -> t = ex_list e ∨ t = ex_tuple e ->
    fntbl_entry api (extend_body e l) -∗ fntbl_entry get impl_Py_TYPE -∗
    fntbl_entry (ex_type e) (impl_Py_IS_TYPE get) -∗
    valid_pointer R p -∗ valid_pointer R q -∗
    valid_pointer R t -∗ valid_pointer R (ex_list e) -∗
    object_type q t -∗ R -∗
    (object_type q t -∗ R -∗ WP call_pair (ex_fast e) p q {{ extend_status Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hne Hclass) "Hapi #Hget #Hcheck #Hp #Hq #Ht #Hlist Htype HR Hnext".
    iApply (wp_extend_start e l api p q (object_type q t ∗ R)%I Φ
      with "Hapi [] [] [$Htype $HR]").
    { iIntros "!> [_ HR]". by iApply "Hp". }
    { iIntros "!> [_ HR]". by iApply "Hq". }
    iIntros (f Ha Hb) "(Ha & Hb & Hrest) [Htype HR]". case_decide; first done.
    extend_jump. wps_bind. rewrite /AddrOf.
    iPoseProof (read_extend_type (ex_type e) _ _ _ _ _ _ Hb
      with "Hget Hcheck Ht Hlist") as "#Hfirst".
    iApply ("Hfirst" with "[$Hb $Htype $HR]"). iIntros (v Hv) "(Hb & Htype & HR)".
    rewrite /same_type in Hv. case_bool_decide.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. extend_jump.
      by iApply (wps_extend_fast e l f p q Φ Ha Hb with "[$Ha $Hb $Hrest] (Hnext Htype HR)").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. extend_jump.
      destruct Hclass as [-> | ->]; first done. wps_bind. rewrite /AddrOf.
      iPoseProof (read_extend_type (ex_type e) _ _ _ _ _ _ Hb
        with "Hget Hcheck Ht Ht") as "#Hsecond".
      iApply ("Hsecond" with "[$Hb $Htype $HR]"). iIntros (u Hu) "(Hb & Htype & HR)".
      rewrite /same_type bool_decide_true in Hu; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. extend_jump.
      by iApply (wps_extend_fast e l f p q Φ Ha Hb with "[$Ha $Hb $Hrest] (Hnext Htype HR)").
  Qed.
End Extend.
