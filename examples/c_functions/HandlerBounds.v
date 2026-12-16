From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop ExceptionStack.
From SnakeEyes.Palladium Require Import HandlerControl.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds RetryBounds.

Section Handler.
  Context {W Id Frame Native : Type}.
  Variable syms : symbols.
  Variable m : handler_stack Id -> call_semantics (W * state) Id Id Frame Native.
  Variable s : handler_stack Id.
  Variable f : Id.
  Variable xs : list Id.
  Variable handler : Id.
  Local Notation attempt := (call (m s) f xs).
  Local Notation recover := (handled_call m s f xs handler).

  Lemma bound_no_catch w n x u :
    call_bound syms attempt w n (Returned x) u ->
    call_bound syms recover w n (Returned x) u.
  Proof.
    intros H σ Hlink. destruct (H σ Hlink) as [Hall Hnext]. split.
    - intros r v τ [(_ & _ & Hrun)|(e & [mid μ] & Hrun & _)].
      + by apply Hall.
      + by destruct (Hall _ _ _ Hrun) as [Hbad _].
    - intros Hroom. destruct (Hnext Hroom) as (τ & Hrun & Hp).
      exists τ. split; last done. left. by exists x.
  Qed.

  (* Both native calls can reuse the same space. The second one sees
     exactly the private state left after the first returns. *)
  Lemma bound_after_catch w n e mid k out after :
    call_bound syms attempt w n (Raised e) mid ->
    call_bound syms (call (m (push_frame (Some e) s)) handler [e]) mid k out after ->
    call_bound syms recover w (Nat.max n k) out after.
  Proof.
    intros Hfirst Hlast σ Hlink. destruct (Hfirst σ Hlink) as [Hall Hnext]. split.
    - intros r v τ [(x & -> & Hrun)|(err & [u μ] & Hrun & Hagain)].
      + by destruct (Hall _ _ _ Hrun) as [Hbad _].
      + destruct (Hall _ _ _ Hrun) as [[= ->] [-> Hp]].
        destruct (proj1 (Hlast μ (preserved_link syms _ _ Hlink Hp)) _ _ _ Hagain)
          as [-> [-> Hq]].
        split; first done. split; first done. by eapply preserved_trans.
    - intros Hroom.
      destruct (Hnext (capacity_down _ _ _ (Nat.le_max_l _ _) Hroom)) as (μ & Hrun & Hp).
      have Hspace := capacity_after _ _ _ Hp (capacity_down _ _ _ (Nat.le_max_r _ _) Hroom).
      destruct (proj2 (Hlast μ (preserved_link syms _ _ Hlink Hp)) Hspace) as (τ & Hagain & Hq).
      exists τ. split; last by eapply preserved_trans.
      right. by exists e,(mid,μ).
  Qed.
End Handler.
