From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules ImportCache.

Section TwoCalls.
  Context {W O P E : Type}.
  Variable add read : cache W O P E.
  Local Notation release := (release_value (module_ops add)).
  Local Notation first bytes := (add_bytes add true bytes).
  Local Notation second key := (get_module read key).

  (* Keep the first root across the second call. The supplied lookup
     key need not name the module that was just added. Independent
     callback effects can change the entry even for equal names. *)
  Definition add_then_get bytes key :=
    chain (first bytes) (λ x, cleanup release x (second key)).

  Lemma added bytes key w x mid out after :
    effect_at (first bytes) w (Returned x) mid ->
    add_then_get bytes key w out after ↔
      ∃ checked, second key mid out checked ∧ release x (pending out) checked after.
  Proof.
    intros Hfirst. by rewrite /add_then_get (chain_at _ _ _ _ _ Hfirst).
  Qed.

  Lemma failed_to_add bytes key w e after :
    effect_at (first bytes) w (Raised e) after ->
    effect_at (add_then_get bytes key) w (Raised e) after.
  Proof. intros Hfirst. by apply chain_error_at. Qed.

  Lemma found bytes key w hit after :
    add_then_get bytes key w (Returned hit) after ↔
      ∃ x mid checked, first bytes w (Returned x) mid ∧
        second key mid (Returned hit) checked ∧ release x None checked after.
  Proof.
    rewrite /add_then_get chain_returned. split.
    - intros (x & mid & Hfirst & seen & Hget & Hd). by exists x,mid,seen.
    - intros (x & mid & seen & Hfirst & Hget & Hd).
      exists x,mid. split; first done. by exists seen.
  Qed.

  Lemma failed bytes key w e after :
    add_then_get bytes key w (Raised e) after ↔
      first bytes w (Raised e) after ∨
      ∃ x mid checked, first bytes w (Returned x) mid ∧
        second key mid (Raised e) checked ∧ release x (Some e) checked after.
  Proof.
    rewrite /add_then_get chain_raised. split.
    - intros [H|(x & mid & Hfirst & seen & Hget & Hd)]; first by left.
      right. by exists x,mid,seen.
    - intros [H|(x & mid & seen & Hfirst & Hget & Hd)]; first by left.
      right. exists x,mid. split; first done. by exists seen.
  Qed.
End TwoCalls.
