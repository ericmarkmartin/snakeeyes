From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects RetryOnce.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds.

Section Retry.
  Context {W Id : Type}.
  Variable syms : symbols.
  Variable act : effect (W * state) Id Id.
  Variable cleanup : Id -> W * state -> W * state -> Prop.
  Local Notation retry := (retry_once act cleanup).

  Lemma preserved_link σ τ : linked syms σ -> preserved σ τ -> linked syms τ.
  Proof. intros Hlink [Ht _]. unfold linked. by rewrite Ht. Qed.

  Lemma bound_first_return w n x u :
    call_bound syms act w n (Returned x) u ->
    call_bound syms retry w n (Returned x) u.
  Proof.
    intros H σ Hlink. destruct (H σ Hlink) as [Hall Hnext]. split.
    - intros r v τ [(_ & _ & Hrun)|(fresh & (e & [mid μ] & Hrun & _) & _)].
      + by apply Hall.
      + by destruct (Hall _ _ _ Hrun) as [Hbad _].
    - intros Hroom. destruct (Hnext Hroom) as (τ & Hrun & Hp).
      exists τ. split; last done. left. by exists x.
  Qed.

  (* The first invocation returns before cleanup. Its two-pointer
     stack slots can be reused by the retry, even though Caesium must
     assign fresh allocation identities to them. *)
  Lemma bound_after_cleanup w n e mid fresh k out after :
    call_bound syms act w n (Raised e) mid ->
    (∀ σ t, cleanup e (mid,σ) t <-> t = (fresh,σ)) ->
    call_bound syms act fresh k out after ->
    call_bound syms retry w (Nat.max n k) out after.
  Proof.
    intros Hfirst Hclean Hlast σ Hlink. destruct (Hfirst σ Hlink) as [Hall Hnext]. split.
    - intros r v τ [(x & -> & Hrun)|(t & (err & [u μ] & Hrun & Hclear) & Hagain)].
      + by destruct (Hall _ _ _ Hrun) as [Hbad _].
      + destruct (Hall _ _ _ Hrun) as [[= ->] [-> Hp]].
        apply Hclean in Hclear as ->.
        destruct (proj1 (Hlast μ (preserved_link _ _ Hlink Hp)) _ _ _ Hagain)
          as [-> [-> Hq]].
        split; first done. split; first done. by eapply preserved_trans.
    - intros Hroom.
      destruct (Hnext (capacity_down _ _ _ (Nat.le_max_l _ _) Hroom)) as (μ & Hrun & Hp).
      have Hspace := capacity_after _ _ _ Hp (capacity_down _ _ _ (Nat.le_max_r _ _) Hroom).
      destruct (proj2 (Hlast μ (preserved_link _ _ Hlink Hp)) Hspace) as (τ & Hagain & Hq).
      exists τ. split; last by eapply preserved_trans.
      right. exists (fresh,μ). split; last done. exists e,(mid,μ). split; [done|by apply Hclean].
  Qed.
End Retry.
