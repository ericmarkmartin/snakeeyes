From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ArgumentSequence ExpressionReach.

(* A context has one distinguished position, including a position
   inside a positional argument list. It records all surrounding
   expressions, never a continuation supplied by the front end. *)
Module Site.
  Inductive context (Name : Type) :=
  | Hole
  | Receiver (sub : context Name) (key : Expr.expression Name)
  | Key (recv : Expr.expression Name) (sub : context Name)
  | Callable (sub : context Name) (args : list (Expr.expression Name))
  | Argument (f : Expr.expression Name) (before : list (Expr.expression Name))
      (sub : context Name) (after : list (Expr.expression Name))
  | Measure (sub : context Name)
  | Box (sub : context Name).
  Arguments Hole {Name}.
  Arguments Receiver {Name} _ _.
  Arguments Key {Name} _ _.
  Arguments Callable {Name} _ _.
  Arguments Argument {Name} _ _ _ _.
  Arguments Measure {Name} _.
  Arguments Box {Name} _.

  Fixpoint plug {Name} (c : context Name) e :=
    match c with
    | Hole => e
    | Receiver sub key => Expr.GetAttr (plug sub e) key
    | Key recv sub => Expr.GetAttr recv (plug sub e)
    | Callable sub args => Expr.Call (plug sub e) args
    | Argument f before sub after => Expr.Call f (before ++ plug sub e :: after)
    | Measure sub => Expr.RawLength (plug sub e)
    | Box sub => Expr.BoxInteger (plug sub e)
    end.

  Section Evaluation.
    Context `{EqDecision Name} {W Id : Type}.
    Variable api : expression_runtime W Id.
    Variable table : pools Id.
    Variable locals : list (Name * datum Id).
    Local Notation run mode := (evaluate api table locals mode).
    Local Notation success e := (Prefix.returns (Prefix.expression api table locals e)).
    Local Notation values es := (Prefix.returns (Prefix.arguments api table locals es)).

    (* Only the receiver, or the callable and preceding arguments,
       can change the world before entering the distinguished site.
       Failure in any of them skips this position entirely. *)
    Fixpoint reaches (c : context Name) w u :=
      match c with
      | Hole => u = w
      | Key recv sub => ∃ x v, success recv w x v ∧ reaches sub v u
      | Argument f before sub _ =>
          ∃ g v vs t, success f w g v ∧ values before v vs t ∧ reaches sub t u
      | Receiver sub _ | Callable sub _ | Measure sub | Box sub => reaches sub w u
      end.

    Definition equivalent e e' w :=
      ∀ mode k fail, run mode e w k fail <-> run mode e' w k fail.

    Theorem substitute c e e' w :
      (∀ u, reaches c w u -> equivalent e e' u) ->
      equivalent (plug c e) (plug c e') w.
    Proof.
      induction c as [|sub IH key|recv sub IH|sub IH args|f before sub IH after|
        sub IH|sub IH] in w |- *; cbn [plug reaches]; intros H mode k fail;
        cbn [evaluate]; unfold followed.
      - by apply H.
      - by apply IH.
      - apply (Prefix.reachable _ (Prefix.expression_law api table locals recv)).
        intros x v Hx. apply IH. intros u Hu. apply H. by exists x,v.
      - by apply IH.
      - apply (Prefix.reachable _ (Prefix.expression_law api table locals f)).
        intros g v Hf.
        rewrite !(evaluate_all_app _ (evaluate_continues api table locals mode)).
        apply (Prefix.reachable _ (Prefix.arguments_law api table locals before)).
        intros vs t Hbefore. cbn [evaluate_all]. apply IH.
        intros u Hu. apply H. by exists g,v,vs,t.
      - by apply IH.
      - by apply IH.
    Qed.

    Lemma as_return e e' w :
      equivalent e e' w <->
      ∀ mode post,
        evaluate_return api table locals mode (Expr.Return e) w post <->
        evaluate_return api table locals mode (Expr.Return e') w post.
    Proof.
      split; first by intros H mode post; apply H.
      intros H mode k fail. exact (H mode (dispatch_exit k fail)).
    Qed.
  End Evaluation.
End Site.
