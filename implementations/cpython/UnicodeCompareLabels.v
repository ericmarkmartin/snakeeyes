From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeComparePlan
  UnicodeCompareFrame UnicodeCompareSwitch.

Local Open Scope string_scope.

Record uo_registers := UORegisters {
  uo_p1 : loc; uo_p2 : loc; uo_end : loc; uo_c1 : loc; uo_c2 : loc
}.

Definition uo_regs (f : var_name -> loc) k :=
  UORegisters (f ("p1_" ++ uo_tag k)) (f ("p2_" ++ uo_tag k))
    (f ("end_" ++ uo_tag k)) (f ("c1_" ++ uo_tag k)) (f ("c2_" ++ uo_tag k)).

Record uo_control := UOControl {
  uo_begin : label; uo_test : label; uo_read : label; uo_exit : label;
  uo_step : label; uo_decide : label; uo_next : label; uo_again : label;
  uo_guard : label; uo_leave : label; uo_join : label
}.

(* Each row names one expansion of COMPARE in the translated switch.
   The lookup lemmas check the actual substituted blocks at all sites. *)
Definition uo_path k :=
  match k with
  | UO12 => UOControl "#86" "#99" "#100" "#101" "#102" "#103" "#104" "__cerb_continue1" "#85" "#87" "#10"
  | UO14 => UOControl "#90" "#93" "#94" "#95" "#96" "#97" "#98" "__cerb_continue3" "#89" "#91" "#10"
  | UO21 => UOControl "#50" "#73" "#74" "#75" "#76" "#77" "#78" "__cerb_continue5" "#49" "#51" "#12"
  | UO22 => UOControl "#54" "#67" "#68" "#69" "#70" "#71" "#72" "__cerb_continue7" "#53" "#55" "#12"
  | UO24 => UOControl "#58" "#61" "#62" "#63" "#64" "#65" "#66" "__cerb_continue9" "#57" "#59" "#12"
  | UO41 => UOControl "#20" "#40" "#41" "#42" "#43" "#44" "#45" "__cerb_continue11" "#19" "#21" "#14"
  | UO42 => UOControl "#24" "#34" "#35" "#36" "#37" "#38" "#39" "__cerb_continue13" "#23" "#25" "#14"
  end.

Definition uo_branch k := uo_entry (UOLoop k).

Lemma uo_begin_lookup e a b f k :
  uo_blocks e a b f !! uo_branch k = Some (Goto (uo_begin (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_next_lookup e a b f k :
  uo_blocks e a b f !! uo_next (uo_path k) = Some (Goto (uo_step (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_again_lookup e a b f k :
  uo_blocks e a b f !! uo_again (uo_path k) = Some (Goto (uo_test (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_exit_lookup e a b f k :
  uo_blocks e a b f !! uo_exit (uo_path k) = Some (Goto (uo_guard (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_guard_lookup e a b f k :
  uo_blocks e a b f !! uo_guard (uo_path k) =
    Some (if{IntOp i32, None}: i2v 0 i32
      then Goto (uo_begin (uo_path k)) else Goto (uo_leave (uo_path k)))%E.
Proof. by destruct k. Qed.

Lemma uo_leave_lookup e a b f k :
  uo_blocks e a b f !! uo_leave (uo_path k) = Some (Goto (uo_join (uo_path k))).
Proof. by destruct k. Qed.

Lemma uo_join_lookup e a b f k :
  uo_blocks e a b f !! uo_join (uo_path k) = Some (Goto "#1").
Proof. by destruct k. Qed.
