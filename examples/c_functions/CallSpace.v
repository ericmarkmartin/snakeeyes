From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.CAPI Require Import NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds
  TraceBounds RetryBounds PolicyAllocations.

Local Open Scope nat_scope.

(* Simultaneous stack space and total entries are different quantities.
   Successive calls can reuse the same addresses. Their allocation
   records remain distinct even after both frames have returned. *)
Section Space.
  Context {W Id : Type}.
  Variable syms : symbols.
  Implicit Types (act : effect (W * state) Id Id) (w : W) (peak total : nat).

  Definition call_space act w peak total out after :=
    trace_bound syms act w peak out after ∧
    ∀ σ, linked syms σ -> ∀ r u τ, act (w,σ) r (u,τ) ->
      record_count τ = record_count σ + 2 * total.

  Lemma space_nested act w n out after :
    nested_bound syms act w n out after -> call_space act w n n out after.
  Proof. done. Qed.

  Lemma space_local act w out after :
    (∀ σ, effect_at act (w,σ) out (after,σ)) ->
    call_space act w 0 0 out after.
  Proof. apply nested_local. Qed.

  Lemma space_redirect act next w mid peak total out after :
    (∀ σ r t, act (w,σ) r t <-> next (mid,σ) r t) ->
    call_space next mid peak total out after -> call_space act w peak total out after.
  Proof.
    intros Heq [Hbound Hcount]. split; first by eapply trace_redirect.
    intros σ Hlink r u τ. rewrite Heq. by apply Hcount.
  Qed.

  Variable first : effect (W * state) Id Id.
  Variable rest : Id -> effect (W * state) Id Id.

  Lemma space_continue w peak total x mid k m out after :
    call_space first w peak total (Returned x) mid ->
    call_space (rest x) mid k m out after ->
    call_space (chain first rest) w (Nat.max peak k) (total + m) out after.
  Proof.
    intros [Hfirst Hn] [Hrest Hm]. split; first by eapply trace_continue.
    intros σ Hlink r u τ (reply & [v μ] & Hcall & Hnext).
    destruct (proj1 (proj1 Hfirst σ Hlink) _ _ _ Hcall) as [-> [-> Hp]].
    rewrite (Hm μ (preserved_link _ _ _ Hlink Hp) _ _ _ Hnext)
      (Hn σ Hlink _ _ _ Hcall) Nat.mul_add_distr_l Nat.add_assoc. done.
  Qed.

  Lemma space_stop w peak total err t :
    call_space first w peak total (Raised err) t ->
    call_space (chain first rest) w peak total (Raised err) t.
  Proof.
    intros [Hfirst Hn]. split; first by eapply trace_stop.
    intros σ Hlink r u τ (reply & [v μ] & Hcall & Hnext).
    destruct (proj1 (proj1 Hfirst σ Hlink) _ _ _ Hcall) as [-> _].
    destruct Hnext as [-> [= -> ->]]. by eapply Hn.
  Qed.
End Space.
