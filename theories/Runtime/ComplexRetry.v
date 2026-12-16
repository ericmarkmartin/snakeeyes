From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Objects GraphEdit
  RetryOnce Methods CheckedMethod Floating ComplexMethods ComplexAccess ComplexTrace
  ComplexGraph ComplexCases.

(* An equivalence proved for a single attempt lifts across both
   invocations. The second one is compared in its own world. *)
Lemma retry_congr {W D E : Type} (first other : effect W D E)
    (release : E -> W -> W -> Prop) :
  (∀ w out after, first w out after <-> other w out after) ->
  ∀ w out after, retry_once first release w out after <-> retry_once other release w out after.
Proof.
  intros Heq w out after. unfold retry_once, recovered_state.
  split; intros [(a & Hout & H)|(fresh & (e & mid & H & Hd) & Hnext)].
  - left. exists a. split; last by apply Heq. done.
  - right. exists fresh. split; last by apply Heq. exists e,mid. by rewrite -Heq.
  - left. exists a. split; last by apply Heq. done.
  - right. exists fresh. split; last by apply Heq. exists e,mid. by rewrite Heq.
Qed.

Definition retire_indicator next e w := emit w (Clear e next).
Definition dismiss e w after := after = retire_indicator None e w.
Definition retried imag x := retry_once (access profile imag x) dismiss.

(* The traceback is the last owner of the first failing callable. Its
   release installs a replacement before retry. Errors raised during
   descriptor access have no captured receiver to release here. *)
Definition ready k :=
  match outcome k with
  | Returned _ => final k
  | Raised e => retire_indicator None e (final k)
  end.
Definition retry_pair k :=
  match k with
  | OrdinaryCall | Real => outcome k
  | GetterError => Raised lookup_error
  | _ => Returned final_pair
  end.
Definition retry_scene k :=
  match k with
  | OrdinaryCall | Real => final k
  | GetterError => emit (ready k) (Bind original)
  | _ => second_scene (ready k)
  end.
Definition retry_reply imag k := map_result (component imag) (retry_pair k).

Lemma retry_getter :
  effect_at (parts profile receiver) (ready GetterError)
    (Raised lookup_error) (retry_scene GetterError).
Proof.
  exact (getter_error profile receiver (ready GetterError) original eq_refl
    (proj2 (visible (ready GetterError))) lookup_error (retry_scene GetterError)
    (λ _ _, iff_refl _)).
Qed.

Theorem retry_at imag k :
  effect_at (retried imag receiver) (start k) (retry_reply imag k) (retry_scene k).
Proof.
  destruct k.
  - exact (immediate_at _ dismiss _ _ _ (component_call OrdinaryCall imag)).
  - exact (retried_at _ dismiss _ _ _ (ready GetterError) _ _
      (component_call GetterError imag) (λ _, iff_refl _)
      (chosen profile imag _ _ _ _ retry_getter)).
  - exact (retried_at _ dismiss _ _ _ (ready BodyError) _ _
      (component_call BodyError imag) (λ _, iff_refl _)
      (chosen profile imag _ _ _ _ (second_call (ready BodyError) eq_refl))).
  - exact (retried_at _ dismiss _ _ _ (ready Invalid) _ _
      (component_call Invalid imag) (λ _, iff_refl _)
      (chosen profile imag _ _ _ _ (second_call (ready Invalid) eq_refl))).
  - exact (retried_at _ dismiss _ _ _ (ready Promote) _ _
      (component_call Promote imag) (λ _, iff_refl _)
      (chosen profile imag _ _ _ _ (second_call (ready Promote) eq_refl))).
  - exact (immediate_at _ dismiss _ _ _ (component_call Real imag)).
  - exact (retried_at _ dismiss _ _ _ (ready RealError) _ _
      (component_call RealError imag) (λ _, iff_refl _)
      (chosen profile imag _ _ _ _ (second_call (ready RealError) eq_refl))).
Qed.

Theorem after_traceback :
  resolve (final BodyError) receiver = Some original /\
  resolve (ready BodyError) receiver = Some replacement /\
  history (retry_scene BodyError) =
    [Bind original; Invoke captured; Unbind captured (Some body_error);
     Clear body_error None; Bind replacement; Invoke updated; Unbind updated None;
     Release exact_value None] /\
  effect_at (retried true receiver) (start BodyError)
    (Returned Seven) (retry_scene BodyError).
Proof.
  split; first exact (proj2 (visible (final BodyError))).
  split; first exact (proj2 (visible (ready BodyError))).
  split; [done|exact (retry_at true BodyError)].
Qed.

Corollary visible_error k :
  pending (retry_reply true k) =
  match k with GetterError => Some lookup_error | _ => None end.
Proof. by destruct k. Qed.

Theorem installed_at imag k :
  effect_at (retry_once (extract (installed profile) (part imag) receiver) dismiss)
    (start k) (retry_reply imag k) (retry_scene k).
Proof.
  intros out after.
  rewrite -(retry_congr _ _ dismiss (access_equiv profile imag receiver)).
  apply retry_at.
Qed.
