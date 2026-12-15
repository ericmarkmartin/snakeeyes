From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields MemoryErrorCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition exception_state interp := interp at{struct__is}ₗ "exc_state".
Definition reserve_head state := state at{struct__Py_exc_state}ₗ "memerrors_freelist".
Definition reserve_count state := state at{struct__Py_exc_state}ₗ "memerrors_numfree".
Definition exception_dict p := p at{struct_baseexception}ₗ "dict".
Definition exception_args p := p at{struct_baseexception}ₗ "args".
Definition last_resort interp :=
  ((interp at{struct__is}ₗ "static_objects") at{struct__Py_interp_static_objects}ₗ "singletons")
      at{struct_interpreter_singletons}ₗ "last_resort_memory_error".
Definition empty_tuple rt :=
  ((rt at{struct_runtime}ₗ "static_objects") at{struct_statics}ₗ "singletons")
      at{struct_singletons}ₗ "tuple_empty".

Lemma reserve_layout :
  Z.of_nat (ly_size struct__is) = 194984 /\
  (Z.of_nat <$> offset_of (sl_members struct__is) "exc_state") = Some 82640 /\
  ly_size struct__Py_exc_state = 32%nat /\
  offset_of (sl_members struct__Py_exc_state) "memerrors_freelist" = Some 8%nat /\
  offset_of (sl_members struct__Py_exc_state) "memerrors_numfree" = Some 16%nat /\
  ly_size struct_baseexception = 72%nat /\
  offset_of (sl_members struct_baseexception) "dict" = Some 16%nat /\
  offset_of (sl_members struct_baseexception) "args" = Some 24%nat.
Proof. vm_compute. done. Qed.

Lemma singleton_layout interp rt :
  last_resort interp = interp +ₗ 194552 ∧ empty_tuple rt = rt +ₗ 88320.
Proof.
  rewrite /last_resort /empty_tuple /GetMemberLoc !shift_loc_assoc. vm_compute. done.
Qed.

Section Fields.
  Context `{!refinedcG Σ}.

  (* Resolve the full extent of a nested field from just the
     allocation bound advertised for its containing object. *)
  Lemma embedded_bounds (sl inner : struct_layout) name p :
    Z.of_nat (default 0%nat (offset_of (sl_members sl) name)) +
      Z.of_nat (ly_size inner) ≤ Z.of_nat (ly_size sl) ->
    loc_in_bounds p (ly_size sl) -∗ loc_in_bounds (p at{sl}ₗ name) (ly_size inner).
  Proof.
    intros Hsize. iIntros "#Hb". iApply (loc_in_bounds_offset with "Hb"); first done.
    all: rewrite /GetMemberLoc; destruct p; simpl; lia.
  Qed.

  Lemma read_embedded P e p sl name :
    is_Some (index_of (sl_members sl) name) ->
    loc_in_bounds p (ly_size sl) -∗ reads_ptr P e p -∗
    reads_ptr P (e at{sl} name)%E (p at{sl}ₗ name).
  Proof.
    intros Hname. iIntros "#Hb #Hread !>" (Φ) "HP Hnext". wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_get_member with "Hb"); [apply val_to_of_loc|done|]. iNext. by iApply "Hnext".
  Qed.

  Lemma reserve_bounds interp :
    loc_in_bounds interp (ly_size struct__is) -∗
    loc_in_bounds (exception_state interp) (ly_size struct__Py_exc_state) ∗
    loc_in_bounds (last_resort interp) (ly_size struct_baseexception).
  Proof.
    iIntros "#Hb". iSplit.
    - iApply (embedded_bounds struct__is struct__Py_exc_state "exc_state" interp with "Hb"). vm_compute. done.
    - iPoseProof (embedded_bounds struct__is struct__Py_interp_static_objects "static_objects" interp
        ltac:(vm_compute; done) with "Hb") as "#Hs".
      iPoseProof (embedded_bounds struct__Py_interp_static_objects struct_interpreter_singletons "singletons" _
        ltac:(vm_compute; done) with "Hs") as "#Hss".
      iApply (embedded_bounds struct_interpreter_singletons struct_baseexception
        "last_resort_memory_error" with "Hss"). vm_compute. done.
  Qed.

  Lemma read_last_resort a interp :
    has_layout_loc a void* -> loc_in_bounds interp (ly_size struct__is) -∗
    reads_ptr (a ↦ val_of_loc interp)
      (&((((!{PtrOp} (Val a)) at{struct__is} "static_objects")
           at{struct__Py_interp_static_objects} "singletons")
           at{struct_interpreter_singletons} "last_resort_memory_error"))%E
      (last_resort interp).
  Proof.
    intros Ha. iIntros "#Hb". rewrite /AddrOf.
    iPoseProof (embedded_bounds struct__is struct__Py_interp_static_objects "static_objects" interp
      ltac:(vm_compute; done) with "Hb") as "#Hs".
    iPoseProof (embedded_bounds struct__Py_interp_static_objects struct_interpreter_singletons
      "singletons" _ ltac:(vm_compute; done) with "Hs") as "#Hss".
    iPoseProof (read_local _ interp Ha) as "#Hlocal".
    iPoseProof (read_embedded _ _ _ struct__is "static_objects" ltac:(by eexists)
      with "Hb Hlocal") as "#Hstatic".
    iPoseProof (read_embedded _ _ _ struct__Py_interp_static_objects "singletons"
      ltac:(by eexists) with "Hs Hstatic") as "#Hsingle".
    by iApply (read_embedded _ _ _ struct_interpreter_singletons "last_resort_memory_error"
      ltac:(by eexists) with "Hss Hsingle").
  Qed.

  Lemma read_empty_tuple rt :
    loc_in_bounds rt (ly_size struct_runtime) -∗
    reads_ptr True (&((((Val rt) at{struct_runtime} "static_objects")
      at{struct_statics} "singletons") at{struct_singletons} "tuple_empty"))%E (empty_tuple rt).
  Proof.
    iIntros "#Hb". rewrite /AddrOf.
    iPoseProof (embedded_bounds struct_runtime struct_statics "static_objects" rt
      ltac:(vm_compute; done) with "Hb") as "#Hs".
    iPoseProof (embedded_bounds struct_statics struct_singletons "singletons" _
      ltac:(vm_compute; done) with "Hs") as "#Hss".
    iAssert (reads_ptr True (Val rt) rt) as "#Hrt".
    { iIntros "!>" (Φ) "_ Hnext". iApply @wp_value. by iApply "Hnext". }
    iPoseProof (read_embedded _ _ _ struct_runtime "static_objects" ltac:(by eexists)
      with "Hb Hrt") as "#Hstatic".
    iPoseProof (read_embedded _ _ _ struct_statics "singletons"
      ltac:(by eexists) with "Hs Hstatic") as "#Hsingle".
    by iApply (read_embedded _ _ _ struct_singletons "tuple_empty"
      ltac:(by eexists) with "Hss Hsingle").
  Qed.
End Fields.
