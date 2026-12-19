From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Widen UCS4Step UnicodeComparePlan
  UnicodeCompareFrame UnicodeCompareLabels.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uo_deref (a : loc) := (use{PtrOp} (Val a))%E.
Definition uo_cast a := UnOp (CastOp PtrOp) PtrOp (uo_deref a).

Definition uo_setup (f : var_name -> loc) t width first :=
  (Val (uo_p1 t) <-{PtrOp} uo_cast (f "data1");
   Val (uo_p2 t) <-{PtrOp} uo_cast (f "data2");
   Val (uo_end t) <-{PtrOp}
     (uo_deref (uo_p1 t)) at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
       (use{IntOp i64} (Val (f "len")));
   Goto first)%E.

Definition uo_guard_expr t yes no :=
  (if{IntOp i32, None}: uo_deref (uo_p1 t) !={PtrOp, PtrOp, i32} uo_deref (uo_end t)
    then Goto yes else Goto no)%E.

Definition uo_unit a width :=
  match width with
  | LongWidth => (use{IntOp u32} (uo_deref a))%E
  | _ => ucs_widen (uo_deref a) width
  end.

Definition uo_word (a : loc) := (use{IntOp u32} (Val a))%E.

Definition uo_get t x y join yes no :=
  (Val (uo_c1 t) <-{IntOp u32} uo_unit (uo_p1 t) x;
   Val (uo_c2 t) <-{IntOp u32} uo_unit (uo_p2 t) y;
   if{IntOp i32, Some join}: uo_word (uo_c1 t) !={IntOp u32, IntOp u32, i32} uo_word (uo_c2 t)
   then Goto yes else Goto no)%E.

Definition uo_mismatch t :=
  Return (IfE (IntOp i32)
    (uo_word (uo_c1 t) <{IntOp u32, IntOp u32, i32} uo_word (uo_c2 t))%E
    (UnOp NegOp (IntOp i32) (Val (i2v 1 i32))) (Val (i2v 1 i32))).

Definition uo_move t x y again :=
  ucs_move (uo_p1 t) x 1 (ucs_move (uo_p2 t) y 1 (Goto again)).

Lemma uo_setup_lookup e a b f k :
  uo_blocks e a b f !! uo_begin (uo_path k) =
    Some (uo_setup f (uo_regs f k) (uo_left k) (uo_test (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_test_lookup e a b f k :
  uo_blocks e a b f !! uo_test (uo_path k) =
    Some (uo_guard_expr (uo_regs f k) (uo_read (uo_path k)) (uo_exit (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_read_lookup e a b f k :
  uo_blocks e a b f !! uo_read (uo_path k) =
    Some (uo_get (uo_regs f k) (uo_left k) (uo_right k) (uo_step (uo_path k))
      (uo_decide (uo_path k)) (uo_next (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_mismatch_lookup e a b f k :
  uo_blocks e a b f !! uo_decide (uo_path k) = Some (uo_mismatch (uo_regs f k)).
Proof. by destruct k. Qed.

Lemma uo_move_lookup e a b f k :
  uo_blocks e a b f !! uo_step (uo_path k) =
    Some (uo_move (uo_regs f k) (uo_left k) (uo_right k) (uo_again (uo_path k))).
Proof. by destruct k. Qed.
