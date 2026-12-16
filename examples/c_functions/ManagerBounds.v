From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds RetryBounds.

Local Open Scope nat_scope.

(* A block may transfer control or suppress an exception. Its final
   observation thus need not itself be a Python object. [history]
   agrees with [call_bound] for the usual object result. *)
Section History.
  Context {W A : Type}.
  Variable syms : symbols.
  Local Notation V := (W * state)%type.
  Definition history (act : V -> A -> V -> Prop) w n out after :=
    ∀ σ, linked syms σ ->
      (∀ r u τ, act (w,σ) r (u,τ) -> r = out ∧ u = after ∧ preserved σ τ) ∧
      (capacity σ n -> ∃ τ, act (w,σ) out (after,τ) ∧ preserved σ τ).

  Lemma history_local act w out after :
    (∀ σ r u, act (w,σ) r u <-> r = out ∧ u = (after,σ)) ->
    history act w 0 out after.
  Proof.
    intros H σ _. split.
    - intros r u τ. rewrite H. intros [-> [= -> ->]]. split; [done|split; [done|apply preserved_refl]].
    - intros _. exists σ. rewrite H. split; [done|apply preserved_refl].
  Qed.

  Lemma history_redirect act next w mid n out after :
    (∀ σ r u, act (w,σ) r u <-> next (mid,σ) r u) ->
    history next mid n out after -> history act w n out after.
  Proof.
    intros Hstep Hnext σ Hlink.
    destruct (Hnext _ Hlink) as [Hall Hexists]. split.
    - intros r u τ. rewrite Hstep. by apply Hall.
    - intros Hspace. destruct (Hexists Hspace) as (τ & Hrun & Hp).
      exists τ. by rewrite Hstep.
  Qed.
End History.

Definition then_history {V A B} (act : V -> A -> V -> Prop)
    (next : A -> V -> B -> V -> Prop) v out t :=
  ∃ reply mid, act v reply mid ∧ next reply mid out t.

Lemma history_compose {W A B} syms
    (act : W * state -> A -> W * state -> Prop)
    (next : A -> W * state -> B -> W * state -> Prop) w n a mid k b after :
  history syms act w n a mid -> history syms (next a) mid k b after ->
  history syms (then_history act next) w (Nat.max n k) b after.
Proof.
  intros Hfirst Hlast σ Hlink. destruct (Hfirst σ Hlink) as [Hall Hnext]. split.
  - intros r v τ (reply & [u μ] & Hstep & Hmore).
    destruct (Hall _ _ _ Hstep) as [-> [-> Hp]].
    destruct (proj1 (Hlast μ (preserved_link _ _ _ Hlink Hp)) _ _ _ Hmore)
      as [-> [-> Hq]]. split; first done. split; first done. by eapply preserved_trans.
  - intros Hroom.
    destruct (Hnext (capacity_down _ _ _ (Nat.le_max_l _ _) Hroom)) as (μ & Hstep & Hp).
    have Hspace := capacity_after _ _ _ Hp (capacity_down _ _ _ (Nat.le_max_r _ _) Hroom).
    destruct (proj2 (Hlast μ (preserved_link _ _ _ Hlink Hp)) Hspace) as (τ & Hmore & Hq).
    exists τ. split; last by eapply preserved_trans.
    by exists a,(mid,μ).
Qed.
