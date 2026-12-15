From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase Calls Comparison.
From SnakeEyes.CPython Require Import Probe TypeChecks RichFrame.

(* Only the physical view uses class addresses and C function pointers.
   A call can mutate either operand's class before another probe. *)
Record rich_slots (W O E : Type) := {
  rd_class : W -> O -> loc;
  rd_subclass : W -> loc -> loc -> bool;
  rd_table : W -> loc -> option addr;
  rd_invoke : addr -> comparison -> O -> O -> effect W O E;
  rd_discard : O -> option E -> W -> W -> Prop
}.
Arguments rd_class {W O E} _.
Arguments rd_subclass {W O E} _.
Arguments rd_table {W O E} _.
Arguments rd_invoke {W O E} _.
Arguments rd_discard {W O E} _.

Definition rd_select {A} s (x y : A) := if rd_reverse s then y else x.
Definition rd_opcode s op := if rd_reverse s then swapped op else op.

Section Model.
  Context {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable slots : rich_slots W O E.

  Definition rd_lookup w x := rd_table slots w (rd_class slots w x).

  Definition rd_priority w x y :=
    let tx := rd_class slots w x in
    let ty := rd_class slots w y in
    negb (same_type tx ty) && rd_subclass slots w ty tx.

  Definition rd_consume z : effect W (option O) E :=
    if identical model z (not_implemented model)
    then λ w out after, out = Returned None ∧ rd_discard slots z None w after
    else succeed (Some z).

  Definition rd_attempt op x y : effect W (option O) E :=
    λ w, match rd_lookup w x with
    | Some fn => chain (rd_invoke slots fn op x y) rd_consume w
    | None => succeed None w
    end.

  Record rich_agreement : Prop := {
    rd_order : forall w x y, prefer_reverse model w x y =
      (rd_priority w x y && present (rd_lookup w y));
    rd_refines : forall op x y w out after, rd_attempt op x y w out after ->
      try_compare model op x y w out after
  }.

  Variable op : comparison.
  Variable x y : O.

  Definition rd_try s :=
    try_compare model (rd_opcode s op) (rd_select s x y) (rd_select s y x).

  Definition rd_run handlers : effect W O E :=
    λ w, phase (attempt model op x y) handlers w (fallback model op x y).

  Lemma rd_done s rest z w after :
    rd_try s w (Returned (Some z)) after ->
    rd_run (rd_reverse s :: rest) w (Returned z) after.
  Proof. intros H. apply PhaseValue, Accepted. by destruct s. Qed.

  Lemma rd_fail s rest e w after :
    rd_try s w (Raised e) after ->
    rd_run (rd_reverse s :: rest) w (Raised e) after.
  Proof. intros H. apply PhaseError, Failed. by destruct s. Qed.

  Lemma rd_later s rest w mid out after :
    rd_try s w (Returned None) mid -> rd_run rest mid out after ->
    rd_run (rd_reverse s :: rest) w out after.
  Proof.
    intros Hfirst Htail. apply phase_step. right. right.
    exists mid. split; last done. by destruct s.
  Qed.
End Model.
