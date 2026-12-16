From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ParseUnits.

(* What a reentrant observer can read after a converter has dropped
   its output root, before clearing the destination. Recording a
   pointer value never gives the observer a reference to its target. *)
Record observation (W O E L : Type) := Observe {
  destination : L;
  subject : O;
  at_world : W;
  indicator : option E;
  pointers : list (option O)
}.
Arguments Observe {W O E L} _ _ _ _ _.
Arguments destination {W O E L} _.
Arguments subject {W O E L} _.
Arguments at_world {W O E L} _.
Arguments indicator {W O E L} _.
Arguments pointers {W O E L} _.

Record view (W O E L : Type) := View {
  world : W;
  values : list (option O);
  history : list (observation W O E L)
}.
Arguments View {W O E L} _ _ _.
Arguments world {W O E L} _.
Arguments values {W O E L} _.
Arguments history {W O E L} _.

Section Queue.
  Context {W O E L C Old : Type}.
  Local Notation addr := (C * L * Old)%type.
  Variable release : O -> option E -> W -> W.

  Definition record p y err i (v : view W O E L) :=
    let after := release y err (world v) in
    View after (<[i:=None]> (values v))
      (history v ++ [Observe p y after err (values v)]).

  (* The index counts positions, including unregistered conversions
     and absent optional arguments. It is not the number of cleanups. *)
  Fixpoint replay (ds : list addr) (steps : list (progress O)) e i v :=
    match ds,steps with
    | d::rest,Wrote y true::tail =>
        replay rest tail e (S i) (record d.1.2 y (Some e) i v)
    | _::rest,_::tail => replay rest tail e (S i) v
    | _,_ => v
    end.

  Fixpoint ready (ps : list L) (ds : list addr) (steps : list (progress O))
      i (vs : list (option O)) : Prop :=
    match ds,steps with
    | [],[] => True
    | d::rest,Wrote y true::tail =>
        ps !! i = Some d.1.2 /\ vs !! i = Some (Some y) /\
        ready ps rest tail (S i) (<[i:=None]> vs)
    | _::rest,_::tail => ready ps rest tail (S i) vs
    | _,_ => False
    end.

  Context {A X : Type}.
  Variable model : unit_model W X A O E.
  Hypothesis releases : ∀ a y e w last,
    dispose model a y e w last <-> last = release y (Some e) w.

  Theorem replay_exact us ds steps e i v last :
    length ds = length us -> length steps = length us ->
    reclaim model us steps e (world v) last <->
      last = world (replay ds steps e i v).
  Proof.
    revert ds steps i v. induction us as [|a us IH]; intros [|d ds] [|step steps] i v Hd Hs;
      simpl in *; try done. injection Hd as Hd. injection Hs as Hs.
    destruct step as [|written|y []]; try by apply IH.
    split.
    - intros (mid & Hdrop & Htail). apply releases in Hdrop. subst mid.
      by apply (IH ds steps (S i) (record d.1.2 y (Some e) i v) Hd Hs).
    - intros H. eexists. split; [by apply releases|].
      by apply (IH ds steps (S i) (record d.1.2 y (Some e) i v) Hd Hs).
  Qed.
End Queue.
