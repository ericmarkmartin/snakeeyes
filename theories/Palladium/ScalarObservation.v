From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Integral Boxing.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects Block BlockRefinement ScalarClosure.

(* Clients observe a number or an exception. Two length_value
   records with the same number can carry different proofs of its
   bounds. None of these projection rules needs proof irrelevance. *)
Section Observation.
  Context {W Id : Type} {max : Z}.
  Variable measure : effect W (length_value max) Id.
  Definition observed_scalar :=
    lift_value (λ n : length_value max, ScalarValue (length_Z n)) measure.
  Variable w : W.
  Variable expected : expression_result Id.
  Variable next : W.

  Lemma observed_scalar_iff :
    effect_at observed_scalar w expected next <->
      (∃ r, measure w r next ∧ scalar_exit r = expected) ∧
      (∀ r t, measure w r t -> scalar_exit r = expected ∧ t = next).
  Proof.
    unfold effect_at, observed_scalar. setoid_rewrite lift_value_exact.
    unfold scalar_exit. split.
    - intros H. split.
      + destruct (proj2 (H _ _) (conj eq_refl eq_refl)) as (r & Hr & Heq). exists r. by split.
      + intros r t Hr. apply H. by exists r.
    - intros [(r & Hr & Heq) Hall] v u. split.
      + intros (x & Hx & ->). by apply Hall.
      + intros [-> ->]. by exists r.
  Qed.

  Lemma observed_format :
    effect_at observed_scalar w expected next -> length_format max expected.
  Proof.
    rewrite observed_scalar_iff length_representation.
    intros [(r & _ & <-) _]. by exists r.
  Qed.

  Context {A : Type}.
  Variable consume : Z -> effect W A Id.
  Theorem consume_scalar_at out after :
    effect_at observed_scalar w expected next ->
    (chain measure (λ n, consume (length_Z n)) w out after <->
      match expected with
      | Returned (ScalarValue z) => consume z next out after
      | Returned (ObjectValue _) => False
      | Raised e => out = Raised e ∧ after = next
      end).
  Proof.
    intros H. apply observed_scalar_iff in H as [Hone Hall]. split.
    - intros (r & t & Hr & Hcont). destruct (Hall _ _ Hr) as [<- <-]. by destruct r.
    - destruct Hone as (r & Hr & <-). intros Hcont. exists r, next. split; first done.
      by destruct r.
  Qed.
End Observation.

Corollary box_observed {W Id max} (model : integral_model W Id Id)
    (measure : Id -> effect W (length_value max) Id) x w expected next out after :
  effect_at (observed_scalar (measure x)) w expected next ->
  (boxed_size model measure x w out after <->
   match expected with
   | Returned (ScalarValue z) => box_integer model z next out after
   | Returned (ObjectValue _) => False
   | Raised e => out = Raised e ∧ after = next
   end).
Proof. apply (consume_scalar_at _ _ _ _ (box_integer model)). Qed.

Corollary encode_observed {W Id Slot} max (lookup : W -> Id -> option Slot)
    (missing : Id -> W -> Id -> W -> Prop) invoke x w expected next z err after :
  effect_at (observed_scalar (length_call max lookup missing invoke x)) w expected next ->
  (size_call max lookup missing invoke x w z err after <->
    after = next ∧
    match expected with
    | Returned (ScalarValue n) => z = n ∧ err = None
    | Returned (ObjectValue _) => False
    | Raised e => z = (-1)%Z ∧ err = Some e
    end).
Proof.
  intros H. apply observed_scalar_iff in H as [Hone Hall]. split.
  - intros (r & Hr & He). destruct (Hall _ _ Hr) as [<- ->].
    by destruct r; injection He as <- <-.
  - destruct Hone as (r & Hr & <-). intros [-> H].
    exists r. split; first done. by destruct r; destruct H as [-> ->].
Qed.

Lemma scalar_body_observed `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    max (c : scalar_closure Name Id) x w expected next :
  let b := scalar_body c in let args := closure_inputs c x in
  is_Some (lower_block b args) ->
  length_format max expected ->
  effect_at (block_operation api b args) w expected next ->
  effect_at (observed_scalar (scalar_method api max c x)) w expected next.
Proof.
  intros b args Hcode Hfits Hrun. apply observed_scalar_iff. split.
  - apply length_representation in Hfits as [r ->].
    exists r. split; last done. apply scalar_method_source. split; first done. by apply Hrun.
  - intros r t Hstep. apply scalar_method_source in Hstep as [_ Hstep]. by apply Hrun.
Qed.

Lemma selected_observed {W Id Slot} max (lookup : W -> Id -> option Slot)
    (missing : Id -> W -> Id -> W -> Prop) invoke x w s expected next :
  lookup w x = Some s ->
  effect_at (observed_scalar (invoke s x)) w expected next ->
  effect_at (observed_scalar (length_call max lookup missing invoke x)) w expected next.
Proof.
  intros Hs. rewrite !observed_scalar_iff. intros [(r & Hr & Heq) Hall]. split.
  - exists r. split; last done. by apply (Dispatch _ _ _ _ _ s).
  - intros r' t Hr'. apply Hall. exact (known_slot Hs Hr').
Qed.
