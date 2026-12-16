From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields Thread SizeDispatch TruthDispatch Probe TypeChecks
  IndexedFrame SingleFrame ListExtend TupleCollectCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_dispatch := TupleDispatch {
  td_list : loc; td_tuple : loc; td_check : loc; td_type : loc;
  td_newref : loc; td_as_tuple : loc; td_null : loc;
  td_memory : loc; td_error : loc; td_next : loc; td_iter : loc;
  td_hint : loc; td_new : loc; td_put : loc; td_drop : loc; td_xdrop : loc; td_resize : loc
}.

Definition tuple_body d :=
  impl_PySequence_Tuple (td_list d) (td_tuple d) (td_memory d) (td_error d) (td_next d)
    (td_as_tuple d) (td_iter d) (td_hint d) (td_new d) (td_put d) (td_drop d)
    (td_check d) (td_xdrop d) (td_resize d) (td_newref d) (td_null d).

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition tuple_entries d api : iProp Σ :=
    (fntbl_entry api (tuple_body d) ∗ fntbl_entry (td_type d) impl_Py_TYPE ∗
      fntbl_entry (td_check d) (impl_Py_IS_TYPE (td_type d)))%I.

  Definition dispatch_target d t :=
    if same_type t (td_tuple d) then td_newref d else td_as_tuple d.

  (* The exact tuple case returns an additional reference to the same
     object. The exact list case delegates conversion to PyList_AsTuple.
     Neither case enters the generic iterator loop. *)
  Theorem wp_PySequence_Tuple_exact d api p t R Φ :
    t = td_tuple d ∨ t = td_list d ->
    tuple_entries d api -∗ valid_pointer R t -∗ valid_pointer R (td_tuple d) -∗
    object_type p t -∗ R -∗
    (object_type p t -∗ R -∗ WP call_ptr (dispatch_target d t) p {{ Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hclass) "(Hapi & #Hget & #Hcheck) #Ht #Htuple Htype HR Hnext".
    iApply (wp_single_frame (tuple_body d) "v" _ _ _ eq_refl eq_refl with "Hapi").
    iIntros (a locals Ha) "Ha Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|result [|item [|newn [|j [|it [|n [|? ?]]]]]]]; try discriminate.
    iDestruct "Hlocals" as "[Hresult Hlocals]".
    iPoseProof (field_bounds with "Htype") as "#Hp".
    single_jump. wps_bind. iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hresult"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hresult".
    wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    single_jump. single_jump. wps_bind. rewrite /AddrOf.
    iPoseProof (read_extend_type _ _ _ p _ _ _ Ha with "Hget Hcheck Ht Htuple") as "#Hfirst".
    iApply ("Hfirst" with "[$Ha $Htype $HR]"). iIntros (v Hv) "(Ha & Htype & HR)".
    rewrite /dispatch_target. destruct (same_type t (td_tuple d)) eqn:Hfirst.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. single_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local a p Ha) as "#Harg". iPoseProof (read_cast with "Harg") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iSpecialize ("Hnext" with "Htype HR"). iApply (wp_wand with "Hnext").
      iIntros (r) "HΦ". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      rewrite /single_post /indexed_locals /=. by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. single_jump. single_jump.
      destruct Hclass as [-> | ->].
      { by rewrite /same_type bool_decide_true in Hfirst. }
      wps_bind. rewrite /AddrOf.
      iPoseProof (read_extend_type _ _ _ p _ _ _ Ha with "Hget Hcheck Ht Ht") as "#Hsecond".
      iApply ("Hsecond" with "[$Ha $Htype $HR]"). iIntros (w Hw) "(Ha & Htype & HR)".
      rewrite /same_type bool_decide_true in Hw; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. single_jump.
      wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
      iSpecialize ("Hnext" with "Htype HR"). iApply (wp_wand with "Hnext").
      iIntros (r) "HΦ". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      rewrite /single_post /indexed_locals /=. by iFrame.
  Qed.

  Lemma wp_PySequence_Tuple_null d api Φ :
    fntbl_entry api (tuple_body d) -∗ WP Call (Val (td_null d)) [] {{ Φ }} -∗
    WP call_ptr api NULL_loc {{ Φ }}.
  Proof.
    iIntros "Hapi Hnull".
    iApply (wp_single_frame (tuple_body d) "v" _ _ _ eq_refl eq_refl with "Hapi").
    iIntros (a locals Ha) "Ha Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|result [|item [|newn [|j [|it [|n [|? ?]]]]]]]; try discriminate.
    iDestruct "Hlocals" as "[Hresult Hlocals]".
    single_jump. wps_bind. iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hresult"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hresult".
    wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    single_jump. wps_bind. iApply (wp_wand with "Hnull"). iIntros (v) "HΦ".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    rewrite /single_post /indexed_locals /=. by iFrame.
  Qed.
End Dispatch.
