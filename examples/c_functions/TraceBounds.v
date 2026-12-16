From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop.
From SnakeEyes.Palladium Require Import FallbackControl FallbackExact.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds SequenceBounds.

Local Open Scope nat_scope.

(* On paths that require no native stack slots, certify that even
   the private allocation history is unchanged. A positive bound
   permits all address choices covered by [call_bound]. *)
Section Paths.
  Context {W Id : Type}.
  Variable syms : symbols.
  Local Notation V := (W * state)%type.
  Implicit Types (act : effect V Id Id) (w : W) (n : nat).

  Definition trace_bound act w n out u :=
    call_bound syms act w n out u ∧
    (n = 0 -> ∀ σ, effect_at act (w,σ) out (u,σ)).

  Lemma trace_local act w out u :
    (∀ σ, effect_at act (w,σ) out (u,σ)) ->
    trace_bound act w 0 out u.
  Proof. intros H. split; [by apply bound_local|done]. Qed.

  Lemma trace_redirect act next w mid n out u :
    (∀ σ r t, act (w,σ) r t <-> next (mid,σ) r t) ->
    trace_bound next mid n out u -> trace_bound act w n out u.
  Proof.
    intros H [Hb Hz]. split; first by eapply bound_redirect.
    intros Hzero σ r t. rewrite H. by apply Hz.
  Qed.

  Section Pair.
  Variable first : effect V Id Id.
  Variable rest : Id -> effect V Id Id.

  Lemma trace_continue w n x mid k out u :
    trace_bound first w n (Returned x) mid ->
    trace_bound (rest x) mid k out u ->
    trace_bound (chain first rest) w (Nat.max n k) out u.
  Proof.
    intros [Hf Hz] [Hs Hk]. split; first by eapply bound_continue.
    intros Hzero σ r t. rewrite (chain_at first rest x _ _ (Hz ltac:(lia) σ)).
    apply Hk. lia.
  Qed.

  Lemma trace_stop w n err u :
    trace_bound first w n (Raised err) u -> trace_bound (chain first rest) w n (Raised err) u.
  Proof.
    intros [Hf Hz]. split; first by apply bound_stop.
    intros Hzero σ. by apply chain_error_at, Hz.
  Qed.

  End Pair.

  Definition then_value (out : api_result Id Id) (y : Id) : api_result Id Id :=
    match out with Returned _ => Returned y | Raised e => Raised e end.

  Lemma trace_next act next w n out u y :
    trace_bound act w n out u ->
    (∀ σ, effect_at next (u,σ) (Returned y) (u,σ)) ->
    trace_bound (chain act (λ _, next)) w n (then_value out y) u.
  Proof.
    intros Hact Hnext. destruct out as [x|e]; last by apply trace_stop.
    replace n with (Nat.max n 0) by lia.
    exact (trace_continue act (λ _, next) w n x u 0 _ _ Hact (trace_local _ _ _ _ Hnext)).
  Qed.

  Context {Label : Type}.
  Variable choose : V -> Label -> list Id -> Id * option Id.
  Variable matches : Id -> bool.
  Variable release : Id -> V -> V -> Prop.
  Variable calls : positional V Id Id.
  Variable key : Label.
  Variable raw : list Id.
  Variable f g : Id.
  Variable w : W.
  Hypothesis Hchoice : ∀ σ, choose (w,σ) key raw = (f,Some g).
  Local Notation service := (fallback_action choose matches release calls key raw).
  Local Notation primary := (calls f raw).
  Local Notation saved := (calls g raw).

  (* The no-match proof only needs to know the entry table for the
     particular native invocation, even if the relation is stuck or
     behaves differently with unlinked code. *)
  Lemma trace_no_match n out u :
    (∀ e, out = Raised e -> matches e = false) ->
    trace_bound primary w n out u -> trace_bound service w n out u.
  Proof.
    intros Hnom [Hf Hz].
    have Hskip σ : (∀ r t, primary (w,σ) r t -> r = out) ->
        ∀ r t, service (w,σ) r t <-> primary (w,σ) r t.
    { intros H. apply (skip_backup choose matches release calls _ _ _ _ _ (Hchoice σ)).
      intros e t Hrun. apply Hnom. by symmetry; eapply H. }
    split.
    - intros σ Hlink. destruct (Hf σ Hlink) as [Hall Hnext].
      have Hout r t : primary (w,σ) r t -> r = out.
      { destruct t as [v τ]. intros Hrun. exact (proj1 (Hall r v τ Hrun)). }
      have Heq := Hskip σ Hout.
      split.
      + intros r v τ. rewrite Heq. apply Hall.
      + intros Hcap. destruct (Hnext Hcap) as (τ & Hrun & Hp). exists τ. by rewrite Heq.
    - intros Hzero σ r t. rewrite (Hskip σ (λ r t Hrun, proj1 (proj1 (Hz Hzero σ r t) Hrun))).
      by apply Hz.
  Qed.

  Lemma trace_match e mid next n out u :
    (∀ σ, effect_at primary (w,σ) (Raised e) (mid,σ)) ->
    matches e = true ->
    (∀ σ t, release e (mid,σ) t <-> t = (next,σ)) ->
    trace_bound saved next n out u ->
    trace_bound service w n out u.
  Proof.
    intros Hfirst Hyes Hclear.
    apply trace_redirect. intros σ.
    exact (run_backup choose matches release calls _ _ _ _ _ (Hchoice σ)
      _ _ _ (Hfirst σ) Hyes (Hclear σ)).
  Qed.
End Paths.
