From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  EffectRefinement OnError OnFailure ExtendLoan.

(* Pointwise laws avoid identifying functions or assuming propositional
   extensionality when comparing two call protocols. *)
Section Pointwise.
  Context {W E A B : Type}.
  Variable first second : effect W A E.
  Variable next more : A -> effect W B E.

  Lemma chain_iff s out t :
    (∀ w r u,first w r u ↔ second w r u) ->
    (∀ x w r u,next x w r u ↔ more x w r u) ->
    chain first next s out t ↔ chain second more s out t.
  Proof.
    intros Hf Hk. split; apply refines_chain.
    - intros w r u. apply Hf.
    - intros x w r u. apply Hk.
    - intros w r u. apply Hf.
    - intros x w r u. apply Hk.
  Qed.

  Lemma release_after_failure (release : B -> option E -> W -> W -> Prop) x s out t :
    (∀ w r u,first w r u ↔ second w r u) ->
    on_error release x first s out t ↔
    on_failure second (λ e w err u,e = err ∧ release x (Some e) w u) s out t.
  Proof.
    intros Heq. destruct out as [v|e].
    - by rewrite keep_success on_failure_returned Heq.
    - rewrite on_failure_raised. split.
      + intros (u & Hf & Hd). exists e,u. rewrite -Heq. done.
      + intros (old & u & Hf & -> & Hd). exists u. rewrite Heq. done.
  Qed.
End Pointwise.

Section Flatten.
  Context {W E A B C D : Type}.
  Variable pack : A -> B -> C.
  Variable release : A -> option E -> W -> W -> Prop.
  Variable first : effect W A E.
  Variable next : A -> effect W B E.
  Variable use : C -> effect W D E.

  Lemma continue_extend s out t :
    chain (extend pack release first next) use s out t ↔
    chain first (λ a,chain (on_error release a (next a)) (λ b,use (pack a b))) s out t.
  Proof.
    rewrite /extend chain_assoc. apply chain_iff; first done.
    intros a u r v. rewrite chain_assoc. apply chain_iff; first done.
    intros b w y z. exact (chain_at _ use _ _ _ (ret_ok (pack a b) w) y z).
  Qed.
End Flatten.
