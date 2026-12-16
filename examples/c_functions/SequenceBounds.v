From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds RetryBounds.

(* Consecutive calls may reuse the physical stack space from either
   invocation. Fresh logical allocation identities remain distinct. *)
Section Sequence.
  Context {W Id : Type}.
  Variable syms : symbols.
  Variable first : effect (W * state) Id Id.
  Variable rest : Id -> effect (W * state) Id Id.

  Lemma bound_continue w n x mid k out after :
    call_bound syms first w n (Returned x) mid ->
    call_bound syms (rest x) mid k out after ->
    call_bound syms (chain first rest) w (Nat.max n k) out after.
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
      by exists (Returned x),(mid,μ).
  Qed.

  Lemma bound_stop w n err t :
    call_bound syms first w n (Raised err) t ->
    call_bound syms (chain first rest) w n (Raised err) t.
  Proof.
    intros Hfirst σ Hlink. destruct (Hfirst σ Hlink) as [Hall Hnext]. split.
    - intros r v τ (reply & [u μ] & Hstep & Hmore).
      destruct (Hall _ _ _ Hstep) as [-> [-> Hp]].
      by destruct Hmore as [-> [= -> ->]].
    - intros Hroom. destruct (Hnext Hroom) as (μ & Hstep & Hp).
      exists μ. split; last done. by exists (Raised err),(t,μ).
  Qed.
End Sequence.
