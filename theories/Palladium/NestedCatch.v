From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionMachine StatementFinally
  Statements StatementCheck StatementAssign CatchSlot.

(* Ordinary statements are leaves. The surrounding constructors
   allow typed handler lists in either side of a try, inside a manager
   or inside cleanup. The same finite shape describes lowered code,
   with names replaced by slot information and expressions by ops. *)
Module Suite.
  Inductive tree (Base Op Place Target : Type) :=
    | Leaf (simple : Base)
    | Try (body : tree Base Op Place Target) (arms : cases Base Op Place Target)
    | With (operand : Op) (target : Place) (body next : tree Base Op Place Target)
    | Finally (mode : cleanup_mode) (body cleanup : tree Base Op Place Target)
    | Evaluate (rhs : Op) (dest : LocalStore.destination Place) (next : tree Base Op Place Target)
  with cases (Base Op Place Target : Type) :=
    | Guard (operand : Op) (target : Target) (body : tree Base Op Place Target)
        (rest : cases Base Op Place Target)
    | Always (body : tree Base Op Place Target)
    | Escape.
  Arguments Leaf {Base Op Place Target} _.
  Arguments Try {Base Op Place Target} _ _.
  Arguments With {Base Op Place Target} _ _ _ _.
  Arguments Finally {Base Op Place Target} _ _ _.
  Arguments Evaluate {Base Op Place Target} _ _ _.
  Arguments Guard {Base Op Place Target} _ _ _ _.
  Arguments Always {Base Op Place Target} _.
  Arguments Escape {Base Op Place Target}.

  Scheme tree_cases := Induction for tree Sort Prop
    with arm_cases := Induction for cases Sort Prop.
  Combined Scheme induction from tree_cases, arm_cases.

  Definition source Name :=
    tree (Stmt.statement Name) (Expr.expression Name) Name (option Name).
  Definition handlers Name :=
    cases (Stmt.statement Name) (Expr.expression Name) Name (option Name).
  Definition code := tree Stmt.code (list instruction) (option nat) bool.
  Definition arms := cases Stmt.code (list instruction) (option nat) bool.

  Definition Return {Name} e : source Name := Leaf (Stmt.End (Expr.Return e)).
  Definition Raise {Name} : source Name := Leaf Stmt.Raise.
  Definition Assign {Name} name expression (next : source Name) :=
    Evaluate expression (LocalStore.Save name) next.
  Definition Do {Name} expression (next : source Name) :=
    Evaluate expression LocalStore.Discard next.
  Definition After {Name} (body : source Name) expression :=
    Finally ResumeExit body (Return expression).
  Definition Override {Name} (body cleanup : source Name) :=
    Finally OverrideExit body cleanup.
End Suite.

Section Check.
  Context `{EqDecision Name} {Id : Type}.
  Variable table : pools Id.

  Definition has_arm (cases : Suite.handlers Name) :=
    match cases with Suite.Escape => false | _ => true end.

  (* An expression run solely for effects may discard its normal
     result. A return or raise from a cleanup suite overrides. *)
  Definition cleanup_shape mode (cleanup : Suite.source Name) :=
    match mode,cleanup with
    | OverrideExit,_ | ResumeExit,Suite.Leaf (Stmt.End _) => true
    | _,_ => false
    end.

  Fixpoint check_suite names (s : Suite.source Name) : option Suite.code :=
    match s with
    | Suite.Leaf stmt => Suite.Leaf <$> check_statement table names stmt
    | Suite.Try body handlers =>
        if has_arm handlers then
          check_suite names body ≫= λ first, Suite.Try first <$> check_handlers names handlers
        else None
    | Suite.With operand target body next =>
        object_code table names (Expr.Return operand) ≫= λ ops,
        check_suite (target::names) body ≫= λ inside,
        Suite.With ops (resolve target names) inside <$> check_suite (target::names) next
    | Suite.Finally mode body cleanup =>
        if cleanup_shape mode cleanup then
          check_suite names body ≫= λ first, Suite.Finally mode first <$> check_suite names cleanup
        else None
    | Suite.Evaluate rhs dest next =>
        object_code table names (Expr.Return rhs) ≫= λ ops,
        Suite.Evaluate ops (LocalStore.locate dest names) <$>
          check_suite (LocalStore.after_names dest names) next
    end
  with check_handlers names (cases : Suite.handlers Name) : option Suite.arms :=
    match cases with
    | Suite.Guard guard target body rest =>
        if arm_fresh target names then
          object_code table names (Expr.Return guard) ≫= λ ops,
          check_suite (arm_names target names) body ≫= λ inside,
          Suite.Guard ops (arm_slot target) inside <$> check_handlers names rest
        else None
    | Suite.Always body => Suite.Always <$> check_suite names body
    | Suite.Escape => Some Suite.Escape
    end.

  Definition lower_suite names argc source :=
    if bool_decide (NoDup names ∧ argc = length names)
    then check_suite names source else None.

  Lemma lower_suite_valid names argc source code :
    lower_suite names argc source = Some code <->
    NoDup names ∧ argc = length names ∧ check_suite names source = Some code.
  Proof. rewrite /lower_suite. case_bool_decide; naive_solver. Qed.

  Lemma checked_try names body cases code :
    check_suite names (Suite.Try body cases) = Some code ->
    ∃ first arms, code = Suite.Try first arms ∧ check_suite names body = Some first ∧
      check_handlers names cases = Some arms.
  Proof.
    cbn [check_suite]. destruct (has_arm cases); last discriminate.
    rewrite bind_Some. intros (first & Hfirst & H).
    apply fmap_Some in H as (arms & Ha & ->). by exists first,arms.
  Qed.

  Lemma checked_with names operand target body next code :
    check_suite names (Suite.With operand target body next) = Some code ->
    ∃ ops inside follow, code = Suite.With ops (resolve target names) inside follow ∧
      object_code table names (Expr.Return operand) = Some ops ∧
      check_suite (target::names) body = Some inside ∧ check_suite (target::names) next = Some follow.
  Proof.
    cbn [check_suite]. rewrite bind_Some. intros (ops & Hg & H).
    apply bind_Some in H as (inside & Hb & H).
    apply fmap_Some in H as (follow & Hn & ->). by exists ops,inside,follow.
  Qed.

  Lemma checked_finally names mode body cleanup code :
    check_suite names (Suite.Finally mode body cleanup) = Some code ->
    ∃ first tail, code = Suite.Finally mode first tail ∧ check_suite names body = Some first ∧
      check_suite names cleanup = Some tail.
  Proof.
    cbn [check_suite]. destruct (cleanup_shape mode cleanup); last discriminate.
    rewrite bind_Some. intros (first & Hfirst & H).
    apply fmap_Some in H as (tail & Hc & ->). by exists first,tail.
  Qed.

  Lemma checked_eval names rhs dest next code :
    check_suite names (Suite.Evaluate rhs dest next) = Some code ->
    ∃ ops tail, code = Suite.Evaluate ops (LocalStore.locate dest names) tail ∧
      object_code table names (Expr.Return rhs) = Some ops ∧
      check_suite (LocalStore.after_names dest names) next = Some tail.
  Proof.
    cbn [check_suite]. rewrite bind_Some. intros (ops & Hrhs & H).
    apply fmap_Some in H as (tail & Htail & ->). by exists ops,tail.
  Qed.

  Lemma checked_guard names guard target body rest arms :
    check_handlers names (Suite.Guard guard target body rest) = Some arms ->
    ∃ ops inside tail, arms = Suite.Guard ops (arm_slot target) inside tail ∧
      arm_fresh target names = true ∧ object_code table names (Expr.Return guard) = Some ops ∧
      check_suite (arm_names target names) body = Some inside ∧ check_handlers names rest = Some tail.
  Proof.
    cbn [check_handlers]. destruct (arm_fresh target names); last discriminate.
    rewrite bind_Some. intros (ops & Hg & H).
    apply bind_Some in H as (inside & Hb & H).
    apply fmap_Some in H as (tail & Ht & ->). by exists ops,inside,tail.
  Qed.
End Check.
