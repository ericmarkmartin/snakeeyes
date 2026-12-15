From Stdlib Require Import ssreflect ZArith.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Runtime Require Import EffectLoop OnError WithIterator.
From SnakeEyes.Runtime Require Import EffectInvariant ArrayDrain LengthHint Indexed SequenceIterator.

Section Drain.
  Context {W O M N C A E : Type}.
  Variable m : array_worker W O M N C A E.
  Variable it : O.
  Variable token : M.
  Variable inv : W -> Prop.
  Variable partial : C -> Prop.
  Variable valid : A -> Prop.

  Record obligations : Prop := Obligations {
    seed_valid : forall n, respects inv partial (seed m n);
    read_valid : respects inv (λ _, True) (read m it token);
    store_valid : forall c x, partial c -> respects inv partial (store m c x);
    finish_valid : forall c, partial c -> respects inv valid (finish m c);
    cancel_valid : forall c e w after,
      partial c -> inv w -> cancel m c e w after -> inv after
  }.

  Lemma step_safe c :
    obligations -> partial c ->
    respects inv (branch_valid partial valid) (step m it token c).
  Proof.
    intros [Hseed Hread Hstore Hfinish Hcancel] Hc w out after Hinv Hrun.
    inversion Hrun as [x mid d last Hr Hw|mid v last Hr Hf|
      e mid last Hr He|x mid e last Hr Hw|mid e last Hr Hf];
      subst; destruct (Hread _ _ _ Hinv Hr) as [Hmid _].
    - exact (Hstore _ _ Hc _ _ _ Hmid Hw).
    - exact (Hfinish _ Hc _ _ _ Hmid Hf).
    - split; [exact (Hcancel _ _ _ _ Hc Hmid He)|done].
    - exact (Hstore _ _ Hc _ _ _ Hmid Hw).
    - exact (Hfinish _ Hc _ _ _ Hmid Hf).
  Qed.

  Lemma build_safe n :
    obligations -> respects inv valid (build m it token n).
  Proof.
    intros H. apply (compose inv partial valid); first exact (seed_valid H n).
    apply loop. by intros c Hc; apply step_safe.
  Qed.
End Drain.

Section Conversion.
  Context {W O M E : Type} {maximum : Z}.
  Variable m : sequence_iterator W O M E maximum.
  Variable inv : W -> Prop.
  Variable valid : O -> Prop.
  Local Notation drop := (release_hint (hints m)).
  Local Notation measure k := (estimate (hints m) (initial_size m k)).

  Record conversions : Prop := Conversions {
    open_safe : forall x, respects inv (λ _, True) (get_stream m x);
    hint_safe : forall k x, respects inv (λ _, True) (measure k x);
    drop_safe : forall obj err w after, inv w -> drop obj err w after -> inv after;
    list_safe : respects inv valid (new_list m);
    extend_safe : forall dst it token n, valid dst ->
      respects inv (λ _, True) (extend m dst it token n);
    tuple_safe : forall it n, respects inv valid (build_tuple m it n)
  }.

  Lemma convert_safe kind src :
    conversions -> respects inv valid (collect_iterator m kind src).
  Proof.
    intros [Hget Hhint Hdrop Hlist Hextend Htuple]. destruct kind.
    - apply (compose inv valid valid _ _ Hlist). intros dst Hdst.
      apply unless_success; last by intros; eapply Hdrop; eassumption.
      apply (compose inv (λ _, True) valid); last by intros; apply constant.
      apply (using_stream inv (λ _, True)); [apply Hget|apply Hhint| |].
      + by intros; apply Hextend.
      + by intros; eapply Hdrop; eassumption.
    - apply (using_stream inv (λ _, True)); [apply Hget|apply Hhint| |].
      + by intros; apply Htuple.
      + by intros; eapply Hdrop; eassumption.
  Qed.
End Conversion.
