From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import NamedLocals UnicodeComparePlan UnicodeCompareFrame
  UnicodeCompareSwitch UnicodeCompareCall.

Local Open Scope string_scope.

Definition uo_external (wide : bool) := if wide then UOWide else UOBytes.
Definition uo_comparison (f : var_name -> loc) (wide : bool) :=
  f (if wide then "cmp_wide" else "cmp").

Record uo_sign_blocks := UOSignBlocks {
  uo_neg : label; uo_nonneg : label; uo_check_pos : label; uo_pos : label;
  uo_zero : label; uo_break : label; uo_resume : label
}.

Definition uo_sign_path (wide : bool) :=
  if wide then UOSignBlocks "#32" "#33" "#27" "#30" "#31" "#28" "#14"
  else UOSignBlocks "#107" "#108" "#82" "#105" "#106" "#83" "#10".

Definition uo_begin_sign e f wide :=
  let z := uo_comparison f wide in
  let pc := uo_sign_path wide in
  (Val z <-{IntOp i32} uo_call e wide f;
   if{IntOp i32, Some (uo_check_pos pc)}: (use{IntOp i32} (Val z)) <{IntOp i32, IntOp i32, i32} (i2v 0 i32)
   then Goto (uo_neg pc) else Goto (uo_nonneg pc))%E.

Definition uo_end_sign f wide :=
  let pc := uo_sign_path wide in
  (if{IntOp i32, Some (uo_break pc)}:
    (use{IntOp i32} (Val (uo_comparison f wide))) >{IntOp i32, IntOp i32, i32} (i2v 0 i32)
   then Goto (uo_pos pc) else Goto (uo_zero pc))%E.

Lemma uo_sign_lookup e a b f wide :
  uo_blocks e a b f !! uo_entry (uo_external wide) = Some (uo_begin_sign e f wide).
Proof. by destruct wide. Qed.

Lemma uo_neg_lookup e a b f wide :
  uo_blocks e a b f !! uo_neg (uo_sign_path wide) =
    Some (Return (UnOp NegOp (IntOp i32) (Val (i2v 1 i32)))).
Proof. by destruct wide. Qed.

Lemma uo_nonneg_lookup e a b f wide :
  uo_blocks e a b f !! uo_nonneg (uo_sign_path wide) = Some (Goto (uo_check_pos (uo_sign_path wide))).
Proof. by destruct wide. Qed.

Lemma uo_positive_lookup e a b f wide :
  uo_blocks e a b f !! uo_check_pos (uo_sign_path wide) = Some (uo_end_sign f wide).
Proof. by destruct wide. Qed.

Lemma uo_pos_lookup e a b f wide :
  uo_blocks e a b f !! uo_pos (uo_sign_path wide) = Some (Return (Val (i2v 1 i32))).
Proof. by destruct wide. Qed.

Lemma uo_zero_lookup e a b f wide :
  uo_blocks e a b f !! uo_zero (uo_sign_path wide) = Some (Goto (uo_break (uo_sign_path wide))).
Proof. by destruct wide. Qed.

Lemma uo_break_lookup e a b f wide :
  uo_blocks e a b f !! uo_break (uo_sign_path wide) = Some (Goto (uo_resume (uo_sign_path wide))).
Proof. by destruct wide. Qed.

Lemma uo_resume_lookup e a b f wide :
  uo_blocks e a b f !! uo_resume (uo_sign_path wide) = Some (Goto "#1").
Proof. by destruct wide. Qed.

Lemma uo_private `{!refinedcG Σ} f wide :
  uo_free f (uo_external wide) ⊣⊢ uo_comparison f wide ↦|it_layout i32|.
Proof.
  by destruct wide; rewrite /uo_free /named_cells /uo_external /uo_case_slots
    big_sepL_cons big_sepL_nil right_id.
Qed.
