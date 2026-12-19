From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Binary.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch TruthCode TruthOps
  BufferMethods VectorDispatchFrame MakeTpCallFrame MakeTpCallPrepare.

Local Open Scope string_scope.

Section MakeTpCall.
  Context `{!refinedcG Σ}.

  Definition mt_slot p typ target :=
    (object_type p typ ∗ ptr_field typ struct__typeobject "tp_call" (pointer target))%I.

  Definition mt_step e t p a n target (Φ : val -> iProp Σ) :=
    match target with
    | None => (WP call_pair (mt_invalid e) t p {{ _, Φ (val_of_loc NULL_loc) }})%I
    | Some fn => mt_build e t p a n fn Φ
    end.

  (* Return the slot and class loans before reporting a non-callable
     object or even allocating the tuple. The saved target need not
     remain installed during subsequent effects. *)
  Definition mt_access e t p a n Φ :=
    (∃ typ target, mt_slot p typ target ∗
       (mt_slot p typ target -∗ mt_step e t p a n target Φ))%I.

  Definition mt_entries e api :=
    (fntbl_entry api (mt_body e) ∗ fntbl_entry (mt_type e) impl_Py_TYPE)%I.

  (* Positional calls through the fallback of _PyObject_VectorcallTstate.
     The argument array and signed count are passed unchanged. Any range,
     lifetime and ownership premises of _PyTuple_FromArray belong to the
     selected step. Only the callable branch needs them. *)
  Theorem wp__PyObject_MakeTpCall e api t p a n count (Φ : val -> iProp Σ) :
    val_to_Z n i64 = Some count ->
    mt_entries e api -∗ mt_access e t p a n Φ -∗
    WP vector_invoke api t p a n NULL_loc {{ Φ }}.
  Proof.
    iIntros (Hv) "[#Hapi #Htype] Haccess".
    iDestruct "Haccess" as (typ target) "((Hobj & Hslot) & Hclose)".
    iApply (wp_mt_frame _ _ _ _ _ _ _ _ _ Hv with "Hapi").
    iIntros (f Hl) "Ht Hp Ha Hn Hk (Hr & Hfn & Hy & Hd)".
    pose proof Hl as (Ht & Hp & Ha & Hn & Hk & _).
    mt_jump. wps_bind.
    iPoseProof (read_type_member "tp_call" (mt_type e) (mt_callable f) p typ
      (pointer target) ltac:(by eexists) Hp with "Htype") as "#Hread".
    iApply ("Hread" with "[$Hp $Hobj $Hslot]"). iIntros "((Hp & Hobj) & Hslot)".
    iDestruct ("Hclose" with "[$Hobj $Hslot]") as "Hstep".
    iApply (wps_store _ _ _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (Hf) "Hfn". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hf with "Hfn"). iIntros "Hfn".
    destruct target as [fn|].
    - iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
      rewrite (bool_decide_false (pointer (Some fn) = NULL_loc)); last by discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. mt_jump.
      by iApply (wps_mt_build _ _ _ _ _ _ _ fn _ Hl Hv with
        "Ht Hp Ha Hn Hk Hfn Hy Hd Hr Hstep").
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. mt_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wp_wand with "Hstep"). iIntros (ignored) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return.
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
      iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
      iPoseProof (forget_pointer _ _ Hf with "Hfn") as "Hfn". by iFrame.
  Qed.
End MakeTpCall.
