From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop.
From SnakeEyes.Palladium Require Import FrameProjection DispatchFollow.

Section Returns.
  Context {W X A E : Type}.
  Variable op : X -> A -> effect W A E.
  Variable x : X.
  Variable k : A.
  Variable w : W.

  Lemma first_aborts e after :
    effect_at (op x k) w (Raised e) after ->
    ∀ out t, use_action op x k w out t <-> out = (None,Raised e) ∧ t = after.
  Proof.
    intros Hfirst [[y|] r] t.
    - split; last by intros [Hbad _]. intros (mid & Hbad & _). by apply Hfirst in Hbad as [Hbad _].
    - destruct r; first by split; [done|intros [Hbad _]]. cbn [use_action]. rewrite Hfirst. naive_solver.
  Qed.

  Lemma two_lookups y mid reply after :
    effect_at (op x k) w (Returned y) mid ->
    effect_at (op x y) mid reply after ->
    ∀ out t, use_action op x k w out t <-> out = (Some y,reply) ∧ t = after.
  Proof.
    intros Hfirst Hnext [[z|] r] t.
    - split.
      + intros (v & Hf & Hs). apply Hfirst in Hf as [[= ->] ->].
        by apply Hnext in Hs as [-> ->].
      + intros [[= -> ->] ->]. exists mid. split; [by apply Hfirst|by apply Hnext].
    - split; last by intros [Hbad _]. destruct r; first done. by intros [Hbad _]%Hfirst.
  Qed.
End Returns.

Section Projection.
  Context {V W Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable abstract : positional W Id Id.
  Variable concrete : positional V Id Id.
  Hypothesis Hproject : projects_calls view valid abstract concrete.

  (* Thread validity through the first call. Reusing the original
     machine state or its original projection here would be unsound. *)
  Theorem project_use f x k v out t :
    use_action (λ a b, concrete f [a;b]) x k v out t ->
    valid v ->
    use_action (λ a b, abstract f [a;b]) x k (view v) out (view t) ∧ valid t.
  Proof.
    destruct out as [[y|] r].
    - intros (u & Hf & Hs) Hv.
      destruct (Hproject _ _ _ _ _ Hf Hv) as [Hfirst Hu].
      destruct (Hproject _ _ _ _ _ Hs Hu) as [Hnext Ht].
      split; last done. by exists (view u).
    - destruct r; first done. apply Hproject.
  Qed.
End Projection.
