From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop.
From SnakeEyes.Palladium Require Import HeldCalls HeldRefinement.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds RetryBounds ManagerBounds.

Local Open Scope nat_scope.

(* A reusable sufficient condition for both directions of a public
   observation. Each call has a deterministic public answer. The
   private implementation can nevertheless choose fresh allocations.
   Sequential requests reuse the same space. *)
Section Bound.
  Context {W V Id : Type}.
  Variable syms : symbols.
  Variable view : V -> W.
  Variable source : positional W Id Id.
  Variable target : positional (V * state) Id Id.
  Variable n : nat.

  Definition bounded_request (req : Held.request Id) :=
    ∀ v, ∃ k r u, k ≤ n ∧
      effect_at (source req.1 req.2) (view v) r (view u) ∧
      call_bound syms (target req.1 req.2) v k r u.

  Theorem bounded_requests requests v σ :
    Forall bounded_request requests ->
    linked syms σ -> capacity σ n ->
    represents_calls (λ t,view t.1) source target requests (v,σ).
  Proof.
    induction 1 as [|[f xs] rest Hstep _ IH] in v,σ |- *; first done.
    intros Hlink Hspace. destruct (Hstep v) as (k & r & u & Hle & Heq & Hbound).
    destruct (Hbound σ Hlink) as [Hall Hex]. split.
    - intros out w. split.
      + intros H. apply Heq in H as [-> ->].
        destruct (Hex (capacity_down _ _ _ Hle Hspace)) as (τ & Hr & _).
        by exists (u,τ).
      + intros ([t τ] & Hr & <-). destruct (Hall _ _ _ Hr) as [-> [-> _]]. by apply Heq.
    - intros y [t τ] H. destruct (Hall _ _ _ H) as [_ [_ Hp]].
      apply IH; [by eapply preserved_link|by eapply capacity_after].
  Qed.
End Bound.

Section History.
  Context {V Id : Type}.
  Variable syms : symbols.
  Variable target : positional (V * state) Id Id.
  Variable x : Id.
  Local Notation act := (Held.execute target x).

  Definition finish_request saved calls (r : api_result Id Id) v out t :=
    match r with
    | Returned y => act calls (y::saved) v out t
    | Raised e => out = (saved,Raised e) ∧ t = v
    end.

  Lemma bound_step f xs calls saved v k reply u n out t :
    call_bound syms (target f xs) v k reply u ->
    history syms (finish_request saved calls reply) u n out t ->
    history syms (act ((f,xs)::calls) saved) v (Nat.max k n) out t.
  Proof.
    apply (history_compose syms (target f xs) (finish_request saved calls)).
  Qed.

  Lemma bound_last f xs saved v k reply u :
    call_bound syms (target f xs) v k reply u ->
    history syms (act [(f,xs)] saved) v k
      (match reply with
       | Returned y => (y::saved,Returned x)
       | Raised e => (saved,Raised e)
       end) u.
  Proof.
    intros H. rewrite -(Nat.max_0_r k).
    eapply bound_step; first exact H. apply history_local. by destruct reply.
  Qed.
End History.
