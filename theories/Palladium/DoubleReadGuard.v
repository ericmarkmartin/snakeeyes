From Stdlib Require Import String PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionExact ExpressionFrame
  ExpressionEffects ExpressionTransition ExpressionSequence ExpressionContext FlowPath FrameMember ParticipantSum GetattrGuard
  CallAgreement GetterHeap GetterProgram DoubleRead DoubleReadRuns.

Local Open Scope string_scope.
Local Open Scope nat_scope.
Import Reads.

(* The registered function implements the pair service. This proof
   needs agreement only on recognized pairs. In particular, it does
   not assign the three-argument builtin to this implementation. *)
Definition field_reader (_ : access_state) f := Nat.eqb f 3.
Definition double_read_checked first :=
  Getattr.specialize access_strings field_reader (view first).

Lemma double_read_call_agrees first f xs w r t :
  call_object (double_read_checked first) f xs w r t <->
  call_object (view first) f xs w r t.
Proof.
  change (Getattr.dispatch access_strings field_reader (view first) f xs w r t <->
    calls first f xs w r t).
  unfold Getattr.dispatch.
  destruct (Getattr.candidate _ _ _ _ _) as [[x n]|] eqn:H; last done.
  apply Getattr.hit in H as (-> & Hf & _). apply Nat.eqb_eq in Hf.
  subst f. symmetry. apply read_service.
Qed.

(* Reconstructing a complete execution through the selected member
   recovers the same guarded expression relation, including all
   actual calls in the descriptor. The original code contains calls
   only. The field primitive in view is used for the summary below. *)
Theorem double_read_guarded first chooser read x w r t :
  calls first 24 [chooser;read;x] w r t <->
  frame_execution (bodies first Both) (double_read_checked first) [chooser;read;x] w r t.
Proof.
  have Hcode := checked first Both [chooser;read;x] eq_refl.
  rewrite /calls (call_selected (semantics first) _ _ _ _
    (selected Both [chooser;read;x] w eq_refl))
    (executed_frame_member access_api (bodies first) (host first)
      (left_member (python first) access_service) dispatch access_native Both).
  rewrite (call_frame_iff (view first) (Getattr.dispatch access_strings field_reader (view first))
    (double_read_call_agrees first)) !(frame_execution_source _ _ _ _ _ _ _ Hcode).
  done.
Qed.

Definition read_field := Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0).
Definition read_summary := Expr.Call (Expr.Local "pick") [read_field;read_field].

Section Summary.
  Variable first : bool.
  Variables chooser x : nat.
  Local Notation args := [chooser;3;x].
  Local Notation env := (body_locals (bodies first Both) args).
  Local Notation same := (Site.equivalent (view first) table env).

  Lemma field_summary w : same access read_field w.
  Proof.
    intros mode k fail.
    have Hcall : expression_path (view first) table mode env access w (calls first 3 [x;6]) w.
    { eapply invoke_path with (fn := 3) (xs := [x;6]) (mid := w); first by apply exact_local.
      eapply exact_cons; first by apply exact_local.
      eapply exact_cons; last apply exact_no_args. by eapply exact_literal with (key := read_key). }
    have Hread : expression_path (view first) table mode env read_field w (fields first x 6) w.
    { eapply field_path with (recv := x) (mid := w) (name := 6); first by apply exact_local.
      by eapply exact_literal with (key := read_key). }
    rewrite Hcall Hread. apply observe_same. intros r t. apply read_service.
  Qed.

  Theorem read_context w : same expression read_summary w.
  Proof.
    intros mode k fail.
    have H1 := Site.substitute (view first) table env
      (Site.Argument (Expr.Local "pick") [] Site.Hole [access]) access read_field w
      (λ t _, field_summary t).
    have H2 := Site.substitute (view first) table env
      (Site.Argument (Expr.Local "pick") [read_field] Site.Hole []) access read_field w
      (λ t _, field_summary t).
    transitivity (evaluate (view first) table env mode
      (Expr.Call (Expr.Local "pick") [read_field;access]) w k fail).
    - exact (H1 mode k fail).
    - exact (H2 mode k fail).
  Qed.
End Summary.

Theorem double_read_summary first chooser x w r t :
  calls first 24 [chooser;3;x] w r t <->
  evaluate_return (view first) table (body_locals (bodies first Both) [chooser;3;x])
    Possible (Expr.Return read_summary) w
    (λ out u, out = tagged_exit ObjectValue r ∧ (u,pending out) = (t,pending r)).
Proof.
  rewrite double_read_guarded
    (call_frame_iff (view first) (Getattr.dispatch access_strings field_reader (view first))
      (double_read_call_agrees first))
    (frame_execution_source _ _ _ _ _ _ _ (checked first Both [chooser;3;x] eq_refl)).
  exact ((proj1 (Site.as_return _ _ _ _ _ _)) (read_context first chooser x w) Possible _).
Qed.
