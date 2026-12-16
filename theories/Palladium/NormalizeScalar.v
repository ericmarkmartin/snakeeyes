From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  OperandSort Block BlockCheck BlockRefinement ScalarClosure ScalarService
  Normalize NormalizeEval NormalizeCheck NormalizeBody.

(* A scalar entry can contain a single source expression with an
   arbitrary number of object captures followed by the receiver. *)
Definition expression_slot {Name Id} (b : expression_body Name Id) captures :=
  ScalarClosure (Block [] b) captures.
Definition normalized_slot {Name Id} (b : expression_body Name Id) captures :=
  ScalarClosure (normalize_body b) captures.

Section Scalar.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable max : Z.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable b : expression_body Name Id.
  Variable captures : list Id.
  Local Notation source := (expression_slot b captures).
  Local Notation target := (normalized_slot b captures).
  Local Notation ready := (scalar_ready api max γ heap extra).
  Local Notation method := (scalar_method api max).

  Theorem normalized_scalar_ready x w :
    ready source x w -> ready target x w.
  Proof.
    intros [Hlive [[code [Hcode Hneeds]] Hrange]]. split.
    - change (Forall (live (heap w)) (body_roots (returning (normalize_body b)) ++ captures)).
      by rewrite normalized_roots.
    - split.
      + pose proof (normalized_analysis b (length (captures ++ [x]))) as Hprogram.
        change (analyze_block (Block [] b) (length (captures ++ [x])) =
          Some (ScalarSort,code)) in Hcode.
        rewrite Hcode in Hprogram. apply fmap_Some in Hprogram as ([s program] & Htarget & [= ->]).
        exists program. split; first exact Htarget.
        apply (analyze_block_iff _ (captures ++ [x])) in Htarget as [Hblock _].
        apply (analyze_block_iff _ (captures ++ [x])) in Hcode as [Hlower _].
        rewrite lower_single in Hlower. apply fmap_Some in Hlower as (ops & Hframe & ->).
        have Hpool : body_pool (returning (normalize_body b)) = body_pool b.
        { unfold normalize_body. by destruct (body_statement b). }
        cbn [normalized_slot scalar_body closure_inputs scalar_captures]. rewrite Hpool.
        eapply normalized_services; [exact Hframe|exact Hblock|exact Hneeds].
      + intros r t Hrun. apply (Hrange r t). by apply normalized_source in Hrun.
  Qed.

  (* Use only readiness at the chosen receiver and world. No global
     assumption about arity, availability or the range of every term. *)
  Theorem normalized_scalar_method x w r t :
    ready source x w ->
    (method target x w r t <-> method source x w r t).
  Proof.
    intros Hready. destruct (normalized_scalar_ready x w Hready) as
      [_ [[program [Hnew _]] _]].
    destruct Hready as [_ [[code [Hold _]] _]].
    apply (analyze_block_iff _ (captures ++ [x])) in Hnew as [Hnew _].
    apply (analyze_block_iff _ (captures ++ [x])) in Hold as [Hold _].
    rewrite !scalar_method_source Hnew Hold /block_operation.
    split; intros [_ Hrun]; split; [by eexists| |by eexists|].
    - by apply normalized_source in Hrun.
    - by apply normalized_source.
  Qed.
End Scalar.
