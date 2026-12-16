From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Errors Result.
From SnakeEyes.Palladium Require Import StatementProjection CatchPattern CatchDecision.

(* A binding can keep private state, such as an import log, without
   changing which classes are valid handler targets. Exception
   normalization has already happened at this boundary. *)
Section Overlay.
  Context {V W Id : Type}.
  Variable view : V -> W.
  Variable steady : V -> V -> Prop.

  Definition overlay_classes (p : exception_view W Id Id) : exception_view V Id Id :=
    {| instance := instance p;
       instance_of v := instance_of p (view v);
       class_of v := class_of p (view v);
       class_valid v := class_valid p (view v);
       instance_sound v := instance_sound p (view v);
       subclass v := subclass p (view v);
       subclass_refl v := subclass_refl p (view v);
       group_items v := group_items p (view v);
       traceback v := traceback p (view v);
       handled v := handled p (view v);
       none_object := none_object p |}.

  Variable p : catch_policy W Id.
  Definition overlay_policy :=
    CatchPolicy (overlay_classes (exception_classes p)) (λ v, test_class p (view v))
      (λ v, test_valid p (view v))
      (λ e x v z t, invalid_target p e x (view v) z (view t) ∧ steady v t).

  Local Notation pattern v x := (check_pattern (exception_classes p) (view v)
    (test_class p (view v)) x).

  Lemma overlay_decision e x v r t :
    decide_catch overlay_policy e x v r t <->
    decide_catch p e x (view v) r (view t) ∧
      match r with Returned _ => t = v | Raised _ => steady v t end.
  Proof.
    unfold decide_catch.
    change (check_pattern (exception_classes overlay_policy) v (test_class overlay_policy v) x)
      with (pattern v x).
    destruct (pattern v x).
    - split; first by intros [Hi [-> ->]].
      intros [[Hi [-> _]] ->]. by split.
    - split.
      + intros [Hi (z & [Hz Hs] & ->)]. split; last done.
        split; first done. by exists z.
      + intros [[Hi (z & Hz & ->)] Hs]. split; first done. by exists z.
  Qed.

  Theorem project_decision (valid : V -> Prop) e x :
    (∀ v t, valid v -> steady v t -> valid t) ->
    projects_answer view valid (decide_catch p e x) (decide_catch overlay_policy e x).
  Proof.
    intros Hkeep v r t Hv Hr. apply overlay_decision in Hr as [H Ht]. split; first done.
    destruct r; first by subst t. by apply (Hkeep v).
  Qed.

  (* Only an invalid target invokes a service. For progress its
     public error state must admit a private extension. *)
  Theorem overlay_match_ready e x v :
    (∀ u, ∃ t, view t = u ∧ steady v t) ->
    match_ready p e x (view v) -> match_ready overlay_policy e x v.
  Proof.
    intros Hlift [Hi Hready]. split; first done.
    intros Hbad. destruct (Hready Hbad) as (z & u & Herror).
    destruct (Hlift u) as (t & <- & Hsteady). by exists z,t.
  Qed.
End Overlay.
