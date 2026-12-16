From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Errors.
From SnakeEyes.Palladium Require Import CatchPattern.

(* [test_class] observes the runtime's exception-class flag. The
   hierarchy relation is the same one used by exception matching in
   Runtime.Errors. No instance or subclass hook is called. *)
Record catch_policy (W Id : Type) := CatchPolicy {
  exception_classes : exception_view W Id Id;
  test_class : W -> Id -> bool;
  test_valid : ∀ w x, test_class w x = true <-> class_valid exception_classes w x;
  invalid_target : Id -> Id -> W -> Id -> W -> Prop
}.
Arguments CatchPolicy {W Id} _ _ _ _.
Arguments exception_classes {W Id} _.
Arguments test_class {W Id} _.
Arguments test_valid {W Id} _.
Arguments invalid_target {W Id} _.

Section Match.
  Context {W Id : Type}.
  Variable policy : catch_policy W Id.
  Variable active target : Id.
  Local Notation view := (exception_classes policy).
  Local Notation pattern w := (check_pattern view w (test_class policy w) target).
  Local Notation decision w xs := (accepts view w (class_of view w active) xs).

  (* Evaluate the target first. Its result and the post-expression
     world determine the classes used for the test. An invalid target
     asks the runtime to raise an error with the original still active. *)
  Definition decide_catch (w : W) (out : api_result bool Id) t :=
    instance_of view w active = Some active ∧
    match pattern w with
    | Some classes => out = Returned (decision w classes) ∧ t = w
    | None => ∃ e, invalid_target policy active target w e t ∧ out = Raised e
    end.

  Definition match_ready w :=
    instance_of view w active = Some active ∧
    (pattern w = None -> ∃ e t, invalid_target policy active target w e t).

  Lemma decision_progress w :
    match_ready w <-> ∃ r t, decide_catch w r t.
  Proof.
    unfold match_ready, decide_catch. destruct (pattern w) as [xs|].
    - split.
      + intros [Hi _]. by exists (Returned (decision w xs)),w.
      + by intros (r & t & Hi & _).
    - split.
      + intros [Hi H]. destruct (H eq_refl) as (e & t & Hbad).
        exists (Raised e),t. split; first done. by exists e.
      + intros (r & t & Hi & e & Hbad & _). split; first done.
        intros _. by exists e,t.
  Qed.

  Lemma match_valid w classes :
    instance_of view w active = Some active ->
    catch_pattern view w target classes ->
    effect_at decide_catch w (Returned (decision w classes)) w.
  Proof.
    intros Hi Hvalid r t. rewrite /decide_catch Hi.
    apply (check_pattern_exact view w _ (test_valid policy w)) in Hvalid. rewrite Hvalid. naive_solver.
  Qed.

  (* A successful Python check also satisfies the common C matching
     relation on the same normalized exception and target. *)
  Theorem match_accepted w b t :
    decide_catch w (Returned b) t ->
    t = w ∧ given_class view w active (class_of view w active) ∧
      ∃ classes, targets view w target classes ∧ b = decision w classes.
  Proof.
    intros [Hi H]. destruct (pattern w) as [classes|] eqn:Hs.
    - destruct H as [[= ->] ->]. split; first done. split.
      + by apply GivenInstance.
      + exists classes. split; last done. apply pattern_targets.
        by apply (check_pattern_exact view w _ (test_valid policy w)).
    - by destruct H as (e & _ & [=]).
  Qed.

  Lemma match_invalid w e t :
    decide_catch w (Raised e) t <->
      instance_of view w active = Some active ∧ pattern w = None ∧
        invalid_target policy active target w e t.
  Proof.
    unfold decide_catch. destruct (pattern w) as [classes|].
    - by split; [intros [_ [[=] _]]|intros [_ [[=] _]]].
    - split.
      + by intros [Hi [x [? [= ->]]]].
      + intros [Hi [_ Hbad]]. split; first done. by exists e.
  Qed.
End Match.
