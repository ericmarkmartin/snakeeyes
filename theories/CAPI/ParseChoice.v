From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text ParseUnits ParseChoice.
From SnakeEyes.Iris Require Import ParseUnits ParseChoice.
From SnakeEyes.CAPI Require Import Reference Forward ParseProfile.
Require SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ParseStrings
  SnakeEyes.CAPI.ParseViews SnakeEyes.CAPI.ParseEncoded SnakeEyes.CAPI.ParseConverters.

(* A single format unit can consume multiple actual arguments. Keep
   the variadic signature at the granularity of one input object. *)
Record projection (D K : Type) := Projection {
  spread : D -> list loc;
  classify : D -> K;
  width : K -> nat;
  checked : forall d, length (spread d) = width (classify d)
}.
Arguments Projection {D K} _ _ _ _.
Arguments spread {D K} _.
Arguments classify {D K} _.
Arguments width {D K} _.
Arguments checked {D K} _.

Definition combine {D F K L} (l : projection D K) (r : projection F L) :
    projection (D + F) (K + L).
Proof.
  refine (Projection
    (λ d, match d with inl p => spread l p | inr q => spread r q end)
    (λ d, match d with inl p => inl (classify l p) | inr q => inr (classify r q) end)
    (λ t, match t with inl k => width l k | inr k => width r k end) _).
  intros [p|q]; apply checked.
Defined.

Definition scalars := Projection ParseScalars.scalar_args
  (λ d, ParseScalars.storage (ParseScalars.kind d)) (λ _,1%nat) (λ _,eq_refl).
Definition views := Projection ParseViews.spread (λ d, ParseViews.signature d.1)
  (λ _,1%nat) (λ _,eq_refl).
Definition guards : projection ParseGuards.output bool.
Proof.
  refine (Projection ParseGuards.guard_args ParseGuards.has_target (λ b, if b then 2%nat else 1%nat) _).
  by intros [[[q|] p] old].
Defined.
Definition encoded : projection ParseEncoded.output bool.
Proof.
  refine (Projection ParseEncoded.spread ParseEncoded.actual (λ b, if b then 3%nat else 2%nat) _).
  by intros [a c p v [[q n]|] b].
Defined.
Definition strings : projection ParseStrings.output (ParseStrings.qualifier * bool).
Proof.
  refine (Projection ParseStrings.spread ParseStrings.actual (λ b, if b.2 then 2%nat else 1%nat) _).
  by intros [a p v [[q n]|]].
Defined.
Definition converters {S} :=
  Projection (@ParseConverters.converter_args S) (λ _,tt) (λ _,2%nat) (λ _,eq_refl).

Section Shape.
  Context {D K : Type}.
  Variable p : projection D K.
  Definition shape kinds ds := (classify p <$> (ds : list D)) = kinds.
  Definition arity (kinds : list K) := foldr (λ k n, (width p k + n)%nat) 0%nat kinds.

  Lemma argument_count kinds ds :
    shape kinds ds -> length (flat_map (spread p) ds) = arity kinds.
  Proof.
    intros <-. induction ds as [|d ds IH]; first done.
    cbn [flat_map]. rewrite length_app checked IH. done.
  Qed.

  Context `{!refinedcG Σ} {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Definition mixed_api kinds :=
    profile_api (spread p) (shape kinds) m runtime input slot (length kinds).

  Definition mixed_api_for permit kinds :=
    profile_for (spread p) (shape kinds) m runtime input slot
      (safe_profile m permit (length kinds)).

  Lemma wp_mixed_for permit kinds (names : list var_name) client api :
    arity kinds = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    mixed_api_for permit kinds api -∗ mixed_api_for permit kinds client.
  Proof.
    iIntros (Hlen Hforward) "Hfn Hapi".
    iApply (wp_forward_profile with "Hfn Hapi"); last done.
    intros w t n us ds bytes _ Hs. by rewrite (argument_count _ _ Hs).
  Qed.

  Lemma wp_mixed kinds (names : list var_name) client api :
    arity kinds = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    mixed_api kinds api -∗ mixed_api kinds client.
  Proof.
    iIntros (Hlen Hforward) "Hfn Hapi".
    iApply (wp_profile with "Hfn Hapi"); last done.
    intros ds _ Hs. by rewrite (argument_count _ _ Hs).
  Qed.
End Shape.
