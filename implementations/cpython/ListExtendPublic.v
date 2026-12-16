From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck
  IndexedFrame ListConcatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Extend.
  Context `{!refinedcG Σ}.

  (* The CPython-specific status API passes the status through directly.
     Both field permissions are returned before _list_extend is invoked. *)
  Theorem wp_PyList_Extend api file has get bad extend p q t flags Φ :
    feature flags (1 ≪ 25) = true ->
    fntbl_entry api (impl_PyList_Extend file has get bad extend) -∗
    fntbl_entry get impl_Py_TYPE -∗ fntbl_entry has impl_PyType_HasFeature -∗
    object_type p t -∗ type_flags t flags -∗
    (object_type p t -∗ type_flags t flags -∗ WP call_pair extend p q {{ Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hflag) "Hfn Htype Hfeature Hp Hflags Hnext".
    iApply (wp_pair_frame _ "self" "iterable" with "Hfn"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hget") as "#Hread".
    indexed_jump. wps_bind. iApply wp_right_operand.
    iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    rewrite Hflag in Hv. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump. indexed_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hself".
    iPoseProof (read_cast with "Hself") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iSpecialize ("Hnext" with "Hp Hflags"). iApply (wp_wand with "Hnext").
    iIntros (r) "HΦ". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.
End Extend.
