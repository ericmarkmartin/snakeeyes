From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionSequence
  ExpressionEffects ExpressionRename.

(* Reserve a rooted constant for a lookup service. This constant is
   neither a user global named getattr nor the descriptor itself.
   Both operands may evaluate arbitrary calls before lookup begins. *)
Fixpoint lower_getattr {Name} (slot : nat) (e : Expr.expression Name) : Expr.expression Name :=
  match e with
  | Expr.GetAttr x key => Expr.Call (Expr.Constant slot)
      [lower_getattr slot x;lower_getattr slot key]
  | Expr.Call f args => Expr.Call (lower_getattr slot f) (lower_getattr slot <$> args)
  | Expr.RawLength x => Expr.RawLength (lower_getattr slot x)
  | Expr.BoxInteger x => Expr.BoxInteger (lower_getattr slot x)
  | _ => e
  end.

Definition with_lookup {W Id} (api : expression_runtime W Id) lookup :=
  ExpressionRuntime (resolve_global api) lookup (call_object api)
    (scalar_bound api) (raw_length api) (wrap_integer api).

Section Lower.
  Context {W Id : Type} `{EqDecision Name}.
  Variable api : expression_runtime W Id.
  Variable lookup : Id -> Id -> effect W Id Id.
  Variable table : pools Id.
  Variable slot : nat.
  Variable service : Id.
  Hypothesis registered : constants table !! slot = Some service.
  Hypothesis implements : ∀ x n w r t,
    call_object api service [x;n] w r t <-> lookup x n w r t.
  Variable locals : list (Name * datum Id).
  Variable mode : observation.
  Local Notation source := (with_lookup api lookup).

  Lemma observe_lookup (x key : datum Id) :
    evaluations_agree
      (observe_effect mode (call_effect api (ObjectValue service) [x;key]))
      (observe_effect mode (attribute_effect source x key)).
  Proof.
    intros w k fail. destruct x as [x|], key as [key|]; try done.
    change (observe_effect mode (lift_value ObjectValue (call_object api service [x;key])) w k fail
      <-> observe_effect mode (lift_value ObjectValue (lookup x key)) w k fail).
    rewrite !observe_lift. apply observe_same, implements.
  Qed.

  (* Compare possible outcomes and the stronger progress/all-results
     interpretation. Ill-sorted operands fail to progress in both. *)
  Theorem evaluate_getattr e :
    evaluations_agree (evaluate api table locals mode (lower_getattr slot e))
      (evaluate source table locals mode e).
  Proof.
    induction e using Expr.expression_induction; cbn [lower_getattr evaluate]; try done.
    - intros w k fail. rewrite registered. cbn [fmap option_fmap option_effect].
      unfold followed at 1. rewrite observe_success.
      cbn [evaluate_all]. unfold followed. cbn beta.
      rewrite IHe1. apply evaluate_continues. intros v mid.
      rewrite IHe2. apply evaluate_continues. intros n u. apply observe_lookup.
    - apply followed_agrees; [apply evaluate_continues|done|]. intros f'.
      apply followed_agrees; last done.
      + apply all_continue, Forall_forall. intros. apply evaluate_continues.
      + apply arguments_agree; [apply evaluate_continues|done].
    - apply followed_agrees; [apply evaluate_continues|done|done].
    - apply followed_agrees; [apply evaluate_continues|done|done].
  Qed.
End Lower.
