From Stdlib Require Import Bool ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Indexed Length Truth.
From SnakeEyes.Palladium Require Import Language Sequences Analysis Infer Decision DecisionAnalysis
  TruthSequence.

(* A false result from the built-in stored length implies an empty
   payload, even when its previous count was unknown. The inference
   would be invalid for a user override or a boolean method. *)
Definition learns_empty info b :=
  match known_slot info, b with Some StoredLength, false => true | _, _ => false end.
Definition refine_length info b :=
  if learns_empty info b then Facts (Some 0) (known_slot info) else info.
Definition refine_items {Id} info b (items : list Id) :=
  if learns_empty info b then [] else items.

Definition length_prediction limit info :=
  let r := measure limit info in
  let yes := Some (refine_length info true) in
  let no := Some (refine_length info false) in
  match known_slot info with
  | None => Predict yes no true
  | Some _ =>
      match success r with
      | None => Predict None None (exceptional r)
      | Some interval =>
          match classify interval with
          | ZeroOnly => Predict None no (exceptional r)
          | NonzeroOnly => Predict yes None (exceptional r)
          | EitherCase => Predict yes no (exceptional r)
          end
      end
  end.

Definition method_prediction mode method info :=
  let f := behavior method in
  let changed := Some (update_facts mode f info) in
  match answer method with
  | None => Predict None None true
  | Some b =>
      let branch := if always_aborts f then None else changed in
      if b then Predict branch None (may_raise f) else Predict None branch (may_raise f)
  end.

Definition predict_truth mode limit family method (_ : unit) (_ : nat) info :=
  match method with
  | None => Some (length_prediction limit info)
  | Some m =>
      if allowed family (behavior m) then Some (method_prediction mode m info) else None
  end.

Definition check_truth mode limit family method d rs :=
  analyze_decision (predict_truth mode limit family method)
    (λ body info, infer mode limit family info rs body) (S d) (length rs).

Lemma method_changed mode method info b changed :
  chosen (method_prediction mode method info) b = Some changed ->
  changed = update_facts mode (behavior method) info.
Proof.
  rewrite /method_prediction. destruct (answer method) as [[|]|],
    (always_aborts (behavior method)), b; simpl; congruence.
Qed.

Lemma length_changed limit info b changed :
  chosen (length_prediction limit info) b = Some changed ->
  changed = refine_length info b.
Proof.
  rewrite /length_prediction. destruct (known_slot info).
  - destruct (success _) as [r|]; last by destruct b.
    destruct (classify r), b; simpl; congruence.
  - destruct b; simpl; congruence.
Qed.

Lemma length_refined {Id} info b (items : list Id) :
  predicts_count items (stored_count info) ->
  predicts_count (refine_items info b items) (stored_count (refine_length info b)).
Proof. rewrite /refine_items /refine_length. by destruct (learns_empty _ _). Qed.

Lemma length_possible {Id} limit (fault : Id) info (n : length_value limit) :
  admits fault (measure limit info) (Returned (length_Z n)) ->
  possible (length_prediction limit info) (negb (Z.eqb (length_Z n) 0)).
Proof.
  rewrite /admits /covers /length_prediction.
  destruct (known_slot info); last by destruct (negb _); eexists.
  destruct (success _) as [r|]; last done. intros Hcontains.
  have Hclass := classify_sound _ _ Hcontains.
  destruct (classify r).
  - rewrite Hclass. by eexists.
  - rewrite (proj2 (Z.eqb_neq _ _) Hclass). by eexists.
  - by destruct (negb _); eexists.
Qed.

Lemma length_errors limit info :
  exceptional (measure limit info) = true -> when_error (length_prediction limit info) = true.
Proof.
  rewrite /length_prediction. destruct (known_slot info); last done.
  destruct (success _) as [r|]; last done. by destruct (classify r).
Qed.
