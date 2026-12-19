From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ternary.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe Thread SequenceCheck LongWord
  VectorFields VectorDispatchFrame PackedCallCode PackedCallFrame PackedCallError PackedCallRead.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  (* PyVectorcall_Call reads the offset directly, independent of the
     vectorcall flag. A nonpositive offset never licenses a pointer read. *)
  Definition pk_fields p typ off target q :=
    (object_type p typ ∗ int_field typ struct__typeobject "tp_vectorcall_offset" i64 off ∗
     if bool_decide (off <= 0) then ⌜target = None⌝ else vector_word p off target q)%I.

  Definition pk_entries env e api :=
    (fntbl_entry api (pk_body env e) ∗
     fntbl_entry (vc_type env) VectorCallCode.impl_Py_TYPE ∗ copy_word (vc_copy env))%I.

  Definition pk_access e t p a k Φ :=
    (∃ typ off target q, pk_fields p typ off target q ∗
       (pk_fields p typ off target q -∗ pk_route e t p a k target Φ))%I.

  Lemma wp_PyVectorcall_Call env e api t p a k w Φ :
    pk_entries env e api -∗ thread_get runtime (vc_get env) t -∗
    runtime w None -∗ (runtime w None -∗ pk_access e t p a k Φ) -∗
    WP call_three api p (val_of_loc a) k {{ Φ }}.
  Proof.
    iIntros "(Hapi & #Htype & #Hcopy) #Hget Hw Haccess".
    iApply (wp_pk_frame with "Hapi"). iIntros (f Hl) "Hparams (Hfn & Ht & Hd)".
    pose proof Hl as (Hp & _).
    vd_jump. iApply (wps_get_thread with "Hget Hw Ht"). iIntros (_) "Ht Hw".
    iDestruct ("Haccess" with "Hw") as (typ off target q) "[Hfields Hclose]".
    iDestruct "Hparams" as "(Hp & Ha & Hk)".
    iDestruct "Hfields" as "(Hobj & Hfield & Hword)".
    iPoseProof (read_receiver_type _ _ p typ Hp with "Htype") as "#Hread".
    wps_bind. iApply (read_int_field _ _ _ struct__typeobject "tp_vectorcall_offset" i64 off _
      ltac:(by eexists) with "Hread [$Hp $Hobj] Hfield").
    iIntros (v Hv) "[Hp Hobj] Hfield".
    iApply (wps_store _ _ _ (IntOp i64) with "Hd"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hd) "Hd". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hd Hv with "Hd"). iIntros "Hd".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_le _ _ _ off 0); [done|done|]. iNext.
    destruct (bool_decide (off <= 0)) eqn:Hoff.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. vd_jump.
      iDestruct "Hword" as %->.
      iPoseProof (forget_int _ _ _ _ Hd Hv with "Hd") as "Hd".
      iApply (wps_pk_error _ _ _ _ _ _ _ _ Hl with "Htype [$Hp $Ha $Hk] Hfn Ht Hd").
      iApply "Hclose". rewrite /pk_fields Hoff. by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. vd_jump.
      iApply (wps_pk_copy _ _ _ _ _ _ _ _ _ target q _ Hl Hd Hv with
        "Htype Hcopy [$Hp $Ha $Hk] Hfn Ht Hd Hword").
      iIntros "Hword". iApply "Hclose". rewrite /pk_fields Hoff. by iFrame.
  Qed.
End Dispatch.
