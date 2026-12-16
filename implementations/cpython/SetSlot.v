From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTemps UCS4Widen
  BytesConcatFrame BytesConcatTemps.

Local Open Scope string_scope.

Definition set_local_ref t (a b dec : loc) tail :=
  (Val (bc_dst t) <-{PtrOp} &(!{PtrOp} (Val a));
   Val (bc_old t) <-{PtrOp} use{PtrOp} (!{PtrOp} (Val (bc_dst t)));
   !{PtrOp} (Val (bc_dst t)) <-{PtrOp} use{PtrOp} (Val b);
   expr: release_local dec (bc_old t);
   tail)%E.

Section Assignment.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* Py_SETREF reloads the old pointer at the time of assignment.
     Its release can use the already-published slot. *)
  Definition set_slot dec pv r R :=
    (∃ old, pointer_word pv old ∗ (pointer_word pv r -∗ WP call_ptr dec old {{ _, R }}))%I.

  Lemma wps_set_local_ref t a b pv r dec R tail Q Φ :
    pointer_word a pv -∗ pointer_word b r -∗ bc_temps t -∗ set_slot dec pv r R -∗
    (pointer_word a pv -∗ b ↦|void*| -∗ bc_temps t -∗ R -∗ WPs tail {{ Q, Φ }}) -∗
    WPs set_local_ref t a b dec tail {{ Q, Φ }}.
  Proof.
    iIntros "Ha Hb Ht (%old & Hp & Hdrop) Hnext".
    iApply (wps_bc_save with "Ha Hp Ht"). iIntros "Ha Hp Hd Ho".
    wps_bind. iApply (read_cursor with "Hb"). iIntros "Hb".
    iDestruct (forget_word with "Hb") as "Hb".
    iApply (wps_bc_change with "Hp Hd Ho Hdrop"). iIntros "Ht HR".
    by iApply ("Hnext" with "Ha Hb Ht HR").
  Qed.
End Assignment.
