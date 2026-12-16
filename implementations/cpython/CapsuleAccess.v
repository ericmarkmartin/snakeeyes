From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields SizeDispatch ReserveCells GCHeader
  ObjectDropType CapsuleCode.

Local Open Scope string_scope.

(* A client only needs a read fraction. A destructor must get back
   the whole word in order to give the allocation back to the heap.
   Use the same read paths but keep the original permission explicit. *)
Inductive capsule_access := BorrowCapsule | OwnCapsule.

Definition cap_member (a : loc) name :=
  (use{PtrOp} ((use{PtrOp} (Val a)) at{struct_capsule} name))%E.

Section Read.
  Context `{!refinedcG Σ}.

  Definition cap_header mode p t :=
    match mode with
    | BorrowCapsule => object_type p t
    | OwnCapsule => type_word p t
    end.

  Lemma header_bounds mode p t :
    cap_header mode p t -∗ loc_in_bounds p 0.
  Proof.
    destruct mode; iIntros "[Hb _]"; iApply (loc_in_bounds_shorten with "Hb"); lia.
  Qed.

  Lemma read_cap_type mode api p t :
    fntbl_entry api impl_Py_TYPE -∗ reads_ptr (cap_header mode p t) (call_ptr api p) t.
  Proof. destruct mode; [apply wp_Py_TYPE|apply wp_Py_TYPE_word]. Qed.

  Definition cap_word mode p name v :=
    match mode with
    | BorrowCapsule => ptr_field p struct_capsule name v
    | OwnCapsule => (loc_in_bounds p (ly_size struct_capsule) ∗
        pointer_word (p at{struct_capsule}ₗ name) v)%I
    end.

  Lemma read_cap_word mode a p name v :
    has_layout_loc a void* -> is_Some (index_of struct_capsule.(sl_members) name) ->
    ⊢ reads_ptr (a ↦ val_of_loc p ∗ cap_word mode p name v) (cap_member a name) v.
  Proof.
    intros Ha Hname. destruct mode.
    - iApply read_field; first done. by iApply read_local.
    - iIntros "!>" (Φ) "(Ha & #Hb & Hv) HΦ".
      iPoseProof (read_local_member a p _ _ Ha Hname with "Hb") as "#Haddr".
      iPoseProof (read_word _ _ _ v with "Haddr") as "#Hread".
      iApply ("Hread" with "[$Ha $Hv]"). iIntros "[Ha Hv]".
      by iApply ("HΦ" with "[$Ha $Hb $Hv]").
  Qed.
End Read.
