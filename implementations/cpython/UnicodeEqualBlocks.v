From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeEqualEncoding UnicodeEqualFrame UnicodeEqualChain.

Local Open Scope string_scope.

(* The four source branches use the same decision pattern with
   different labels, tests and increments. Each lookup is checked
   against the translated and substituted function by conversion. *)
Definition ue_check_at w :=
  match w with UE1 => "#8" | UE2 => "#13" | UE3 => "#18" | UE4 => "#22" end.
Definition ue_failure_at w :=
  match w with UE1 => "#10" | UE2 => "#15" | UE3 => "#20" | UE4 => "#24" end.
Definition ue_accept_at w :=
  match w with UE1 => "#11" | UE2 => "#16" | UE3 => "#21" | UE4 => "#25" end.
Definition ue_advance_at w :=
  match w with UE1 => "#9" | UE2 => "#14" | UE3 => "#19" | UE4 => "#23" end.

Definition ue_check_block e (f : var_name -> loc) w :=
  IfS (IntOp i32) (Some (ue_advance_at w))
    (ue_tests (ue_surrogate e) (f "s") (f "ends") (f "ch") w)
    (Goto (ue_failure_at w)) (Goto (ue_accept_at w)).

Definition ue_advance_block (f : var_name -> loc) w :=
  ((Val (f "s")) <-{PtrOp}
    (use{PtrOp} (Val (f "s"))) at_offset{it_layout u8, PtrOp, IntOp i32}
      (i2v (Z.of_nat (ue_count w)) i32);
    Goto "#7")%E.

Lemma ue_check_lookup e a b c f w :
  ue_blocks e a b c f !! ue_check_at w = Some (ue_check_block e f w).
Proof. by destruct w. Qed.

Lemma ue_failure_lookup e a b c f w :
  ue_blocks e a b c f !! ue_failure_at w = Some (Return (Val (i2v 0 i32))).
Proof. by destruct w. Qed.

Lemma ue_accept_lookup e a b c f w :
  ue_blocks e a b c f !! ue_accept_at w = Some (Goto (ue_advance_at w)).
Proof. by destruct w. Qed.

Lemma ue_advance_lookup e a b c f w :
  ue_blocks e a b c f !! ue_advance_at w = Some (ue_advance_block f w).
Proof. by destruct w. Qed.
