From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects
  FixedFrame ScalarClosure ScalarObservation ScalarClient.

Definition resume_scalar {Id F} xs zs (next : code F) (out : outcome Id) :=
  match out with
  | Returned n => InFrame xs (n :: zs) next
  | Raised e => Finished (Raised e)
  end.

Lemma resume_observed {Id F max} xs zs (next : code F)
    (out : api_result (length_value max) Id) (r : outcome Id) :
  scalar_exit out = tagged_exit ScalarValue r ->
  bind_result xs zs next out = resume_scalar xs zs next r ∧ pending out = pending r.
Proof. by destruct out, r; try discriminate; intros [= <-]. Qed.

Definition read_steps {Id} (first second : outcome Id) :=
  match first with
  | Raised _ => 2
  | Returned _ => match second with Raised _ => 3 | Returned _ => 4 end
  end.

Section Traces.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation fixed := (fixed_frame m).
  Local Notation read x := (observed_scalar (size_action m x)).

  Lemma fixed_register xs zs i z w :
    zs !! i = Some z ->
    fixed (InFrame xs zs (ReturnScalar i)) (w,None) 1 (Returned z) (w,None).
  Proof.
    intros Hi. eapply fixed_step; [eapply ScalarStep; exact Hi| |apply fixed_final].
    intros ? ? Hs. inversion Hs; subst. split; congruence.
  Qed.

  Lemma fixed_copy xs zs i x next w n out final :
    xs !! i = Some x ->
    fixed (InFrame (x :: xs) zs next) (w,None) n out final ->
    fixed (InFrame xs zs (Copy i next)) (w,None) (S n) out final.
  Proof.
    intros Hi Hnext. eapply fixed_step; [eapply CopyStep; exact Hi| |exact Hnext].
    intros ? ? Hs. inversion Hs; subst. split; congruence.
  Qed.

  Lemma fixed_bind_measure xs zs i x next w (r : outcome Id) t n out final :
    xs !! i = Some x ->
    effect_at (read x) w (tagged_exit ScalarValue r) t ->
    fixed (resume_scalar xs zs next r) (t,pending r) n out final ->
    fixed (InFrame xs zs (BindLength i next)) (w,None) (S n) out final.
  Proof.
    intros Hi H Hnext. apply observed_scalar_iff in H as [(v & Hv & Heq) Hall].
    eapply fixed_step.
    - eapply BindLengthStep; [exact Hi|exact Hv].
    - intros ? ? Hs. inversion Hs; subst.
      lazymatch goal with
      | Ha : size_action _ ?y _ ?u _ |- _ =>
        assert (He : y = x) by congruence; rewrite He in Ha;
        destruct (Hall _ _ Ha) as [Hsame ->];
        destruct (resume_observed xs zs next v r Heq) as [-> ->];
        by destruct (resume_observed xs zs next u r Hsame) as [-> ->]
      end.
    - by destruct (resume_observed xs zs next v r Heq) as [-> ->].
  Qed.

  (* Copy plus one or two measurements. ReturnScalar runs only
     when neither operation raised. *)
  Theorem fixed_repeated_read keep x w (first second : outcome Id) t u :
    effect_at (read x) w (tagged_exit ScalarValue first) t ->
    (∀ z, first = Returned z -> effect_at (read x) t (tagged_exit ScalarValue second) u) ->
    fixed (Running [x] (repeated_read keep)) (w,None)
      (read_steps first second) (repeated_answer keep first second)
      (repeated_world first t u,pending (repeated_answer keep first second)).
  Proof.
    intros Hfirst Hsecond.
    destruct first as [n|e].
    - specialize (Hsecond n eq_refl).
      destruct second as [z|err].
      all: eapply fixed_copy with (x:=x); first done.
      all: eapply fixed_bind_measure; [done|exact Hfirst|].
      all: eapply fixed_bind_measure; [done|exact Hsecond|].
      + apply fixed_register. by destruct keep.
      + apply fixed_final.
    - eapply fixed_copy with (x:=x); first done.
      eapply fixed_bind_measure; [done|exact Hfirst|apply fixed_final].
  Qed.
End Traces.
