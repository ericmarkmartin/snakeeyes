From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  IndexedFrame ListExtend ListExtendCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record fast_env := FastEnv {
  sf_list : loc; sf_tuple : loc; sf_check : loc; sf_type : loc; sf_newref : loc;
  sf_error : loc; sf_iter : loc; sf_collect : loc; sf_drop : loc;
  sf_matches : loc; sf_set : loc; sf_thread : loc; sf_null : loc
}.

Definition fast_body f :=
  impl_PySequence_Fast (sf_error f) (sf_list f) (sf_tuple f) (sf_iter f) (sf_collect f)
    (sf_drop f) (sf_check f) (sf_matches f) (sf_set f) (sf_thread f) (sf_newref f) (sf_null f).

Section Fast.
  Context `{!refinedcG Σ}.

  Definition fast_entries f api : iProp Σ :=
    (fntbl_entry api (fast_body f) ∗ fntbl_entry (sf_type f) impl_Py_TYPE ∗
      fntbl_entry (sf_check f) (impl_Py_IS_TYPE (sf_type f)))%I.

  (* Only the second comparison needs the tuple class. When the list
     comparison succeeds CPython returns without reading the message or
     the tuple class. *)
  Theorem wp_PySequence_Fast_exact f api p msg t R Φ :
    t = sf_list f ∨ t = sf_tuple f ->
    fast_entries f api -∗ valid_pointer R t -∗ valid_pointer R (sf_list f) -∗
    object_type p t -∗ R -∗
    (object_type p t -∗ R -∗ WP call_ptr (sf_newref f) p {{ Φ }}) -∗
    WP call_pair api p msg {{ Φ }}.
  Proof.
    iIntros (Hclass) "(Hapi & #Hget & #Hcheck) #Ht #Hlist Htype HR Hnext".
    iApply (wp_pair_frame (fast_body f) "v" "m" _ _ _ _ eq_refl eq_refl with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|thread [|it [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hthread & Hit & _)".
    iPoseProof (field_bounds with "Htype") as "#Hp".
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    indexed_jump. indexed_jump. wps_bind. rewrite /AddrOf.
    iPoseProof (read_extend_type _ _ _ p _ _ _ Ha with "Hget Hcheck Ht Hlist") as "#Hfirst".
    iPoseProof (flag_or_if _ _ (Call (Val (sf_check f))
      [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E; Val (sf_tuple f)]) _
      (same_type t (sf_tuple f)) with "Hfirst []") as "#Htest".
    { iIntros "!> %Hmiss".
      destruct Hclass as [-> | ->].
      - rewrite /same_type bool_decide_true in Hmiss; [discriminate|done].
      - by iApply (read_extend_type _ _ _ p _ _ _ Ha with "Hget Hcheck Ht Ht"). }
    iApply ("Htest" with "[$Ha $Htype $HR]"). iIntros (v Hv) "(Ha & Htype & HR)".
    have Hok : (same_type t (sf_list f) || same_type t (sf_tuple f)) = true.
    { destruct Hclass as [-> | ->]; apply orb_true_iff; [left|right];
        by rewrite /same_type bool_decide_true. }
    rewrite Hok in Hv. iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Harg". iPoseProof (read_cast with "Harg") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iSpecialize ("Hnext" with "Htype HR"). iApply (wp_wand with "Hnext").
    iIntros (r) "HΦ". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.
End Fast.
