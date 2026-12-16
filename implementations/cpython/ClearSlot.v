From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTemps UCS4Widen ReferenceWrappers
  BytesConcatFrame BytesConcatTemps.

Local Open Scope string_scope.

(* The Py_CLEAR expansion for a caller-owned indirect slot has the
   same assignments in PyBytes_Concat and PyUnicode_Append. *)
Definition clear_load t (a : loc) nz skip :=
  (Val (bc_dst t) <-{PtrOp} &(!{PtrOp} (Val a));
   Val (bc_old t) <-{PtrOp} use{PtrOp} (!{PtrOp} (Val (bc_dst t)));
   if{IntOp i32, None}: (use{PtrOp} (Val (bc_old t))) !={PtrOp, PtrOp, i32} (Val NULL_loc)
   then Goto nz else Goto skip)%E.

Definition clear_drop t (dec : loc) finish :=
  (!{PtrOp} (Val (bc_dst t)) <-{PtrOp} Val NULL_loc;
    expr: release_local dec (bc_old t); Goto finish)%E.

Section Clear.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* The releasing operation receives the cleared slot, so a
     finalizer can inspect it before the release returns. *)
  Definition clear_slot (dec pv p : loc) R :=
    (if bool_decide (p = NULL_loc) then pointer_word pv p -∗ R
     else loc_in_bounds p 0 ∗
       (pointer_word pv NULL_loc -∗ WP call_ptr dec p {{ _, R }}))%I.

  Lemma wps_clear_slot t a pv p dec nz skip finish (Q : gmap string stmt) R Φ :
    Q !! nz = Some (clear_drop t dec finish) ->
    Q !! skip = Some (Goto finish) ->
    pointer_word a pv -∗ pointer_word pv p -∗ bc_temps t -∗ clear_slot dec pv p R -∗
    (a ↦|void*| -∗ bc_temps t -∗ R -∗ WPs Goto finish {{ Q, Φ }}) -∗
    WPs clear_load t a nz skip {{ Q, Φ }}.
  Proof.
    iIntros (Hnz Hskip) "Ha Hp Ht Hcall Hnext".
    iApply (wps_bc_save with "Ha Hp Ht"). iIntros "Ha Hp Hd Ho".
    iPoseProof (forget_word with "Ha") as "Ha".
    wps_bind. iApply wp_left_operand. iApply (read_cursor with "Ho"). iIntros "Ho".
    rewrite /clear_slot. case_bool_decide as Hz.
    - subst p. iApply (wp_reference_test _ _ _ (val_to_of_loc NULL_loc));
        first iApply wp_if_precond_null.
      rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ _ Hskip). iNext.
      iApply ("Hnext" with "Ha [Hd Ho] (Hcall Hp)"). iSplitL "Hd"; by iApply forget_word.
    - iDestruct "Hcall" as "[#Hbound Hcall]".
      iApply (wp_reference_test _ _ _ (val_to_of_loc p));
        first by iApply wp_if_precond_alloc.
      rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ _ Hnz). iNext.
      iApply (wps_bc_change _ _ _ _ _ R with "Hp Hd Ho Hcall").
      iIntros "Ht Hpost". by iApply ("Hnext" with "Ha Ht Hpost").
  Qed.
End Clear.
