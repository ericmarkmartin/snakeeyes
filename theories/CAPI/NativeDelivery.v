From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import ExceptionDelivery.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeClosed.

(* Run a closed Caesium expression to synchronize a binding's error
   state. Carry the producer's logical world unchanged through each
   instruction. No C return value is exposed as a Python result. *)
Section Delivery.
  Context {W E : Type}.
  Variable program : E -> runtime_expr.

  Inductive deliver_c : runtime_expr -> W * state -> option runtime_expr -> W * state -> Prop :=
  | DeliverStep e σ q τ w : c_step e σ q τ -> deliver_c e (w,σ) (Some q) (w,τ)
  | DeliverValue v σ w : deliver_c (of_val v) (w,σ) None (w,σ).

  Definition native_delivery : delivery (W*state) E runtime_expr := Delivery program deliver_c.

  Lemma delivery_from_path w e σ v τ :
    native_path e σ v τ ->
    delivery_path native_delivery e (w,σ) (w,τ).
  Proof.
    induction 1.
    - apply DeliveryDone. apply DeliverValue.
    - eapply DeliveryMore; last done. by apply DeliverStep.
  Qed.

  Lemma delivery_to_path w e σ u :
    delivery_path native_delivery e (w,σ) u ->
    ∃ v τ, native_path e σ v τ ∧ u = (w,τ).
  Proof.
    intros H. remember (w,σ) as initial. revert w σ Heqinitial.
    induction H as [e a b Hval|e a q b u Hstep _ IH]; intros w σ ->.
    - inversion Hval; subst. do 2 eexists. split; [apply PathDone|done].
    - inversion Hstep; subst.
      destruct (IH _ _ eq_refl) as (v & last & Hpath & ->).
      exists v,last. split; last done. by eapply PathStep.
  Qed.

  Theorem native_delivery_safe w e σ (post : state -> Prop) :
    adequate (Λ:=c_lang) NotStuck e σ (λ _ τ, post τ) ->
    delivery_safe native_delivery e (w,σ) (λ u, u.1 = w ∧ post u.2).
  Proof.
    intros Hsafe.
    exists (λ q u, u.1 = w ∧ adequate (Λ:=c_lang) NotStuck q u.2 (λ _ τ, post τ)).
    split; first done. intros q [z τ] [Hz Hq]. cbn in Hz. subst z.
    split.
    - destruct (native_progress _ _ _ Hq) as [(v & -> & _)|(a & ρ & Hstep)].
      + do 2 eexists. apply DeliverValue.
      + do 2 eexists. by apply DeliverStep.
    - intros next u Hstep. inversion Hstep; subst.
      + split; first done. by eapply native_after_step.
      + split; first done. exact (native_path_result _ _ _ _ _ Hq (PathDone _ _)).
  Qed.
End Delivery.
