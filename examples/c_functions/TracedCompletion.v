From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram.
From SnakeEyes.Palladium Require Import TracedProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds TraceBounds
  TracedBounds.

Local Open Scope nat_scope.

Section History.
  Context {W Event Id : Type}.
  Variable syms : symbols.
  Local Notation V := (W * list Event)%type.
  Variable act : effect (V * state) Id Id.
  Variable schedule : program V Id Id.
  Hypothesis Htrace : traced syms act schedule.

  (* Every completion, independent of how much space was available.
     An unchanged event log proves the private state is identical. *)
  Lemma traced_result w log σ r u tail τ :
    linked syms σ -> act ((w,log),σ) r ((u,tail),τ) ->
    schedule (w,log) = (r,(u,tail)) ∧ preserved σ τ ∧ (tail = log -> τ = σ).
  Proof.
    intros Hlink Hrun. have Hb := Htrace w log.
    destruct (schedule (w,log)) as [answer [v l]].
    destruct Hb as (events & Hlog & Hall & Hz).
    destruct (proj1 (Hall σ Hlink) _ _ _ Hrun) as [-> [[= -> ->] Hp]].
    split; first done. split; first done. intros Heq.
    destruct events as [|a events].
    - apply (Hz eq_refl σ) in Hrun as [_ [= ->]]. done.
    - rewrite Hlog in Heq. apply (f_equal length) in Heq.
      rewrite length_app in Heq. cbn in Heq. lia.
  Qed.

  (* The capacity assumption is needed in the witness direction. *)
  Lemma traced_exact w log σ r u tail :
    linked syms σ -> capacity σ 1 ->
    (schedule (w,log) = (r,(u,tail)) <->
     ∃ τ, act ((w,log),σ) r ((u,tail),τ) ∧ preserved σ τ).
  Proof.
    intros Hlink Hcap. split.
    - intros Hpred. have Hb := Htrace w log. rewrite Hpred in Hb.
      destruct Hb as (events & _ & Hbound & _).
      apply (proj2 (Hbound σ Hlink)). eapply capacity_down; last exact Hcap.
      destruct events; cbn; lia.
    - intros (τ & Hrun & _). exact (proj1 (traced_result _ _ _ _ _ _ _ Hlink Hrun)).
  Qed.

  Lemma traced_public (high : effect W Id Id) w log σ r u :
    predicts high schedule -> linked syms σ -> capacity σ 1 ->
    (high w r u <->
      ∃ tail τ, act ((w,log),σ) r ((u,tail),τ) ∧ preserved σ τ).
  Proof.
    intros Hpublic Hlink Hcap. specialize (Hpublic w log).
    have Hiff := λ l, traced_exact w log σ r u l Hlink Hcap.
    destruct (schedule (w,log)) as [answer [v actual]].
    split.
    - intros H. apply Hpublic in H as [Hr Hu]. subst r u. exists actual. by apply Hiff.
    - intros (tail & H). apply Hiff in H as [= Hr Hu _]. subst r u. by apply Hpublic.
  Qed.
End History.
