From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace VectorCall StackScene
  StackTrace ArgumentStack RepeatCall.

Definition step := invoke_stack model memory MethodEntry words.

Lemma same_receiver w x after : step w (Returned x) after -> x = 6.
Proof.
  intros H. apply method_exact in H as [Hout _].
  destruct w as [[] [] rs events]; by inversion Hout.
Qed.

Theorem repeated m :
  effect_at (twice step no_change) (start m) (returned m) (final m).
Proof.
  have Hrun := exact_pair step no_change (start m) method_run method_exact
    (λ _ _ _ _, iff_refl _).
  change (effect_at (twice step no_change) (start m) (finish m).1 (finish m).2) in Hrun.
  by rewrite execution in Hrun.
Qed.
