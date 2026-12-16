From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Objects
  Attributes CheckGraph GraphEdit Methods CheckedMethod Floating ResultCheck ComplexMethods
  ComplexAccess ComplexTrace ComplexGraph.

Definition bound k := emit (start k) (Bind original).
Definition called k := emit (bound k) (Invoke captured).
Definition detached k := emit (called k) (Unbind captured None).
Definition warned k := emit (detached k) (Warn (Some replacement)).
Definition bad_type := emit (detached Invalid) (Reject wrong).
Definition rebound w := emit w (Bind replacement).
Definition recalled w := emit (rebound w) (Invoke updated).
Definition result_ready w := emit (recalled w) (Unbind updated None).
Definition second_scene w := emit (result_ready w) (Release exact_value None).

Definition outcome k : api_result (symbol * symbol) nat :=
  match k with
  | OrdinaryCall => Returned provisional
  | GetterError => Raised lookup_error
  | BodyError => Raised body_error
  | Invalid => Raised type_error
  | Promote => Raised warning_error
  | Real => Returned (MinusOne,Zero)
  | RealError => Raised float_error
  end.
Definition final k :=
  match k with
  | OrdinaryCall | Promote => emit (warned k) (Release subclass (pending (outcome k)))
  | GetterError => bound k
  | BodyError => emit (called k) (Unbind captured (Some body_error))
  | Invalid => emit bad_type (Release wrong (Some type_error))
  | Real | RealError => emit (start k) (AsDouble receiver)
  end.
Definition reply imag k := map_result (component imag) (outcome k).

Lemma initial_method k :
  resolve (start k) receiver = if has_method k then Some original else None.
Proof. exact (proj2 (visible (start k))). Qed.

Lemma after_unbind k : resolve (detached k) receiver = Some replacement.
Proof. exact (proj2 (visible (detached k))). Qed.

Lemma call_at f w :
  effect_at (call_function calls f []) w (call_result f w) (emit w (Invoke f)).
Proof. intros out after. split; [by intros [_ H]|by intros H; split]. Qed.

Lemma warning_at k :
  effect_at (warn_complex profile receiver subclass) (detached k)
    (match k with Promote => Raised warning_error | _ => Returned tt end) (warned k).
Proof.
  intros out after.
  cbn [warn_complex profile].
  by rewrite /warn_result after_unbind bool_decide_true.
Qed.

Lemma wrong_at :
  effect_at (reject (A:=symbol * symbol) (invalid_complex profile receiver wrong))
    (detached Invalid) (Raised type_error) bad_type.
Proof.
  intros out after. split; first by intros (e & -> & -> & ->).
  intros [-> ->]. by exists type_error.
Qed.

Lemma fallback_at k :
  has_method k = false ->
  effect_at (parts profile receiver) (start k) (outcome k) (final k).
Proof.
  intros Hk. have Hmiss := initial_method k. rewrite Hk in Hmiss.
  have Hraw : effect_at (as_double floating receiver) (start k)
    (float_result receiver (start k)) (emit (start k) (AsDouble receiver)) by done.
  unfold effect_at. rewrite (missing profile receiver (start k) eq_refl Hmiss).
  destruct k; try discriminate; exact (map_at (real_pair profile) _ _ _ _ Hraw).
Qed.

Lemma original_call :
  effect_at (parts profile receiver) (start OrdinaryCall) (outcome OrdinaryCall) (final OrdinaryCall).
Proof.
  exact (warned_return profile receiver (start OrdinaryCall) original eq_refl
    (initial_method OrdinaryCall) captured (bound OrdinaryCall) (λ _ _, iff_refl _)
    subclass (called OrdinaryCall) (detached OrdinaryCall)
    (call_at captured (bound OrdinaryCall)) (λ _, iff_refl _)
    provisional (warned OrdinaryCall) (final OrdinaryCall) eq_refl eq_refl
    (warning_at OrdinaryCall) eq_refl (λ _, iff_refl _)).
Qed.

Theorem first_call k :
  effect_at (parts profile receiver) (start k) (outcome k) (final k).
Proof.
  destruct k.
  - exact original_call.
  - exact (getter_error profile receiver (start GetterError) original eq_refl
      (initial_method GetterError) lookup_error (bound GetterError) (λ _ _, iff_refl _)).
  - exact (call_error profile receiver (start BodyError) original eq_refl
      (initial_method BodyError) captured (bound BodyError) (λ _ _, iff_refl _)
      body_error (called BodyError) (final BodyError)
      (call_at captured (bound BodyError)) (λ _, iff_refl _)).
  - exact (invalid_return profile receiver (start Invalid) original eq_refl
      (initial_method Invalid) captured (bound Invalid) (λ _ _, iff_refl _)
      wrong (called Invalid) (detached Invalid) (call_at captured (bound Invalid))
      (λ _, iff_refl _) type_error bad_type (final Invalid) eq_refl eq_refl
      wrong_at (λ _, iff_refl _)).
  - exact (failed_warning profile receiver (start Promote) original eq_refl
      (initial_method Promote) captured (bound Promote) (λ _ _, iff_refl _)
      subclass (called Promote) (detached Promote) (call_at captured (bound Promote))
      (λ _, iff_refl _) warning_error (warned Promote) (final Promote) eq_refl eq_refl
      (warning_at Promote) (λ _, iff_refl _)).
  - by apply fallback_at.
  - by apply fallback_at.
Qed.

Theorem component_call k imag :
  effect_at (access profile imag receiver) (start k) (reply imag k) (final k).
Proof. exact (chosen profile imag _ _ _ _ (first_call k)). Qed.

Lemma second_call w :
  replaced w = true ->
  effect_at (parts profile receiver) w (Returned final_pair) (second_scene w).
Proof.
  intros Hr. have Hf := proj2 (visible w). rewrite Hr in Hf.
  exact (exact_return profile receiver w replacement eq_refl Hf
    updated (rebound w) (λ _ _, iff_refl _) exact_value (recalled w) (result_ready w)
    (call_at updated (rebound w)) (λ _, iff_refl _) final_pair (second_scene w)
    eq_refl eq_refl (λ _, iff_refl _)).
Qed.

Lemma successful_edit k z : outcome k = Returned z -> replaced (final k) = true.
Proof. by destruct k. Qed.

Theorem separated :
  resolve (called OrdinaryCall) receiver = Some original /\
  resolve (detached OrdinaryCall) receiver = Some replacement /\
  effect_at (access profile false receiver) (start OrdinaryCall) (Returned MinusOne)
    (final OrdinaryCall) /\
  effect_at (access profile true receiver) (final OrdinaryCall) (Returned Seven)
    (second_scene (final OrdinaryCall)).
Proof.
  split; first exact (proj2 (visible (called OrdinaryCall))).
  split; first apply after_unbind. split; first exact (component_call OrdinaryCall false).
  exact (chosen profile true _ _ _ _ (second_call (final OrdinaryCall) eq_refl)).
Qed.
