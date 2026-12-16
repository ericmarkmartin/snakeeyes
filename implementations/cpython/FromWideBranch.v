From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Branch FromWideWord FromWideScanFrame
  FromWideFrame FromWideStep.

Local Open Scope string_scope.

Definition fw_slots f (byte : bool) := if byte then ff_byte f else ff_short f.
Definition fw_test (byte group : bool) :=
  if byte then (if group then "#26" else "#29") else (if group then "#20" else "#23").
Definition fw_body (byte group : bool) :=
  if byte then (if group then "#27" else "#30") else (if group then "#21" else "#24").
Definition fw_exit (byte group : bool) :=
  if byte then (if group then "#28" else "#31") else (if group then "#22" else "#25").

Definition fw_compare a byte group :=
  (if{IntOp i32, None}: (use{PtrOp} (Val (cv_iter a))) <{PtrOp, PtrOp, i32}
       (use{PtrOp} (Val (loop_limit a group)))
   then Goto (fw_body byte group)
   else Goto (fw_exit byte group))%E.

Lemma fw_test_lookup e r f byte group :
  fw_blocks e r f !! fw_test byte group =
    Some (fw_compare (fw_slots f byte) byte group).
Proof. by destruct byte, group, r. Qed.

Lemma fw_step_lookup e r f byte group :
  fw_blocks e r f !! fw_body byte group =
    Some (fw_step (fw_slots f byte) (narrow_width byte) group (Goto (fw_test byte group))).
Proof. by destruct byte, group, r. Qed.

Lemma fw_next_lookup e r f byte :
  fw_blocks e r f !! fw_exit byte true = Some (Goto (fw_test byte false)).
Proof. by destruct byte, r. Qed.
