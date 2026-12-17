From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ScopedCall.

(* A service can change additional state, such as the caller's globals,
   while agreeing with a smaller implementation on its own projection.
   Both the return and projected final state must agree on errors too. *)
Section Projection.
  Context {W S A E : Type}.
  Variable view : W -> S.
  Implicit Types (f : program W A E) (g : program S A E).

  Definition projects f g :=
    ∀ w,(f w).1 = (g (view w)).1 ∧ view (f w).2 = (g (view w)).2.

  Lemma observed f g w r t :
    projects f g -> f w = (r,t) -> g (view w) = (r,view t).
  Proof.
    intros H Hrun. destruct (H w) as [Hr Ht]. rewrite Hrun in Hr,Ht.
    rewrite [g (view w)]surjective_pairing. by rewrite -Hr -Ht.
  Qed.

End Projection.

Section Composition.
  Context {W S E : Type}.
  Variable view : W -> S.
  Local Notation fits := (projects view).

  Lemma project_bind {A B} (f : program W A E) g
      (next : A -> program W B E) (sub : A -> program S B E) :
    fits f g -> (∀ x,fits (next x) (sub x)) ->
    fits (EffectProgram.bind f next) (EffectProgram.bind g sub).
  Proof.
    intros H Hnext w. destruct (f w) as [[x|e] t] eqn:Hrun;
      rewrite /EffectProgram.bind Hrun (observed view _ _ _ _ _ H Hrun); [apply Hnext|done].
  Qed.

  Lemma project_cleanup {A X} (f : program W A E) g (release : X -> option E -> W -> W) drop x :
    fits f g -> (∀ err w,view (release x err w) = drop x err (view w)) ->
    fits (cleanup_with release x f) (cleanup_with drop x g).
  Proof.
    intros H Hdrop w. destruct (H w) as [Hr Ht]. rewrite /cleanup_with /=.
    by rewrite Hr Hdrop Ht.
  Qed.

  Lemma project_scoped {A X} (acquire : program W X E) (first : program S X E)
      (body : X -> program W A E) (call : X -> program S A E) release drop :
    fits acquire first -> (∀ x,fits (body x) (call x)) ->
    (∀ x err w,view (release x err w) = drop x err (view w)) ->
    fits (run_scoped acquire body release) (run_scoped first call drop).
  Proof.
    intros Hfirst Hbody Hd. apply project_bind; first done.
    intros x. apply project_cleanup; [apply Hbody|apply Hd].
  Qed.
End Composition.
