From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReserveFields IntegerCell ExceptionFieldsCode.

Local Open Scope string_scope.

Definition suppress_addr p := p at{struct_baseexception}ₗ "suppress_context".

Definition mark_suppression (a : loc) s :=
  (((!{PtrOp} (Val a)) at{struct_baseexception} "suppress_context") <-{IntOp u8}
     UnOp (CastOp (IntOp u8)) (IntOp i32) (i2v 1 i32); s)%E.

Section Suppression.
  Context `{!refinedcG Σ}.

  Definition suppression_byte p flag :=
    integer_field (suppress_addr p) u8 (bool_to_Z flag).

  (* The write always happens. Setting the cause to NULL also sets
     this byte to one, including when it was already one at entry. *)
  Lemma wps_mark_suppression blocks Φ a p flag s :
    has_layout_loc a void* ->
    loc_in_bounds p (ly_size struct_baseexception) -∗
    a ↦ val_of_loc p -∗ suppression_byte p flag -∗
    (a ↦ val_of_loc p -∗ suppression_byte p true -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (mark_suppression a s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "#Hp Ha Hflag Hnext".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_embedded _ _ p struct_baseexception "suppress_context" ltac:(by eexists)
      with "Hp Hlocal") as "#Haddr".
    iPoseProof (forget_integer with "Hflag") as "Hslot".
    rewrite /mark_suppression. wps_bind.
    iApply (wp_cast_int _ _ (i2v 1 u8) 1); [done|done|]. iNext.
    wps_bind. iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ u8 _ 1%Z with "Hslot"); first done.
    by iApply "Hnext".
  Qed.
End Suppression.
