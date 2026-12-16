From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen GCHeader ObjectDropCode.

Local Open Scope string_scope.

Definition drop_type (get a : loc) :=
  (Call (Val get) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))])%E.

Section Read.
  Context `{!refinedcG Σ}.

  (* Preserve full write permission to the type word. A later free
     callback can return that field as part of the allocation. *)
  Lemma wp_Py_TYPE_word api p t :
    fntbl_entry api impl_Py_TYPE -∗ reads_ptr (type_word p t) (call_ptr api p) t.
  Proof.
    iIntros "#Hfn !>" (Φ) "[#Hb Htype] Hnext".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local_member a p struct__object "ob_type" Ha ltac:(by eexists)
      with "Hb") as "#Hfield".
    iPoseProof (read_word _ _ _ t with "Hfield") as "#Hread".
    iApply ("Hread" with "[$Ha $Htype]"). iIntros "[Ha Htype]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("Hnext" with "[$Hb $Htype]").
  Qed.

  Lemma read_drop_type api a p t P :
    reads_ptr P (call_ptr api p) t -∗
    reads_ptr (pointer_word a p ∗ P) (drop_type api a) t.
  Proof.
    iIntros "#Hread !>" (Φ) "[Ha HP] Hnext".
    rewrite /drop_type. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor a p) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Hread" with "HP"). iIntros "HP".
    by iApply ("Hnext" with "[$Ha $HP]").
  Qed.

  Definition destructor_slot t f := ptr_field t struct__typeobject "tp_dealloc" f.
  Definition free_slot t f := ptr_field t struct__typeobject "tp_free" f.
End Read.
