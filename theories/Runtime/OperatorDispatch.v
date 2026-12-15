From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase.

(* A selected handler is only required in worlds reachable after every
   earlier handler declined. Retain the original list across callbacks. *)
Section Reachable.
  Context {W S O E : Type}.
  Variable invoke : S -> effect W (option O) E.

  Definition slot_reached (choices : list S) w s mid :=
    exists before rest, choices = before ++ s :: rest /\
      attempts invoke before w (Returned None) mid.

  Lemma reached_first s rest w : slot_reached (s :: rest) w s w.
  Proof. exists [], rest. split; first done. constructor. Qed.

  Lemma reached_later s rest w mid t last :
    invoke s w (Returned None) mid ->
    slot_reached rest mid t last -> slot_reached (s :: rest) w t last.
  Proof.
    intros Hfirst (before & tail & -> & Hbefore). exists (s :: before), tail.
    split; first done. by eapply Declined; eassumption.
  Qed.

  Lemma reached_member choices w s mid :
    slot_reached choices w s mid -> s ∈ choices.
  Proof.
    intros (before & rest & -> & _). apply elem_of_app. right. by left.
  Qed.

  Lemma reached_single s w t mid :
    slot_reached [s] w t mid <-> t = s /\ mid = w.
  Proof.
    split; last by intros [-> ->]; apply reached_first.
    intros ([|u before] & rest & Heq & Hpath).
    - inversion Heq. inversion Hpath. done.
    - injection Heq as _ Hbad. destruct before; discriminate.
  Qed.

  Lemma declined_empty w mid :
    attempts invoke [] w (Returned None) mid <-> mid = w.
  Proof. split; [by intros Hrun; inversion Hrun|by intros ->; constructor]. Qed.

  Lemma declined_one s w mid :
    attempts invoke [s] w (Returned None) mid <-> invoke s w (Returned None) mid.
  Proof.
    split.
    - intros Hrun. inversion Hrun; subst. match goal with
        | Htail : attempts _ [] _ _ _ |- _ => inversion Htail; subst; done end.
    - intros Hrun. eapply Declined; [done|constructor].
  Qed.
End Reachable.

(* The tag can carry more than the ordered candidate list. For ternary
   power, the modulus selector needs the pair chosen before any decline. *)
Record dispatch_stage (W X T S O E : Type) := Stage {
  select_tag : X -> W -> T;
  order_slots : T -> list S;
  invoke_slot : X -> S -> effect W (option O) E
}.
Arguments Stage {W X T S O E} _ _ _.
Arguments select_tag {W X T S O E} _.
Arguments order_slots {W X T S O E} _.
Arguments invoke_slot {W X T S O E} _.

Definition initially {X W : Type} (_ : X) (_ : W) := True.

Section Stage.
  Context {W X T S O E : Type}.
  Variable stage : dispatch_stage W X T S O E.
  Variable ready : X -> W -> Prop.

  Definition choices x w := order_slots stage (select_tag stage x w).

  Definition at_slot x s mid :=
    exists w, ready x w /\ slot_reached (invoke_slot stage x) (choices x w) w s mid.

  Definition after_stage tag x mid :=
    exists w, ready x w /\ select_tag stage x w = tag /\
      attempts (invoke_slot stage x) (choices x w) w (Returned None) mid.

  Definition run_stage (next : T -> X -> effect W O E) x : effect W O E :=
    λ w, phase (invoke_slot stage x) (choices x w) w (next (select_tag stage x w) x).
End Stage.

Section Binary.
  Context {W O S E : Type}.
  Variable model : operator_model W O S E.
  Variable request : binary_request.
  Local Notation args := (O * O)%type.

  Definition binary_first : dispatch_stage W args (list S) S O E :=
    Stage (λ x, inplace_handlers model request x.1) id
      (λ x, invoke_binary model request x.1 x.2).
  Definition binary_pair : dispatch_stage W args (candidates S) S O E :=
    Stage (λ x, binary_slots model request x.1 x.2) priority
      (λ x, invoke_binary model request x.1 x.2).
  Definition binary_finish (x : args) := fallback_call model request x.1 x.2.

  Definition binary_stages := run_stage binary_first
    (λ _, run_stage binary_pair (λ _, binary_finish)).

  Lemma binary_stages_exact x y : binary_stages (x,y) = binary_call model request x y.
  Proof. reflexivity. Qed.
End Binary.

Section Power.
  Context {W O S E : Type}.
  Variable model : power_model W O S E.
  Variable how : mode.
  Local Notation args := (O * O * O)%type.

  Definition power_invoke (x : args) := invoke_power _ _ _ _ model x.1.1 x.1.2 x.2.

  Definition power_first : dispatch_stage W args (option S) S O E :=
    Stage (λ x w, match how with
      | InPlace => inplace_power _ _ _ _ model w x.1.1
      | Ordinary => None end) one_slot power_invoke.
  Definition power_pair_stage : dispatch_stage W args (candidates S) S O E :=
    Stage (λ x w, power_pair _ _ _ _ model w x.1.1 x.1.2) priority power_invoke.
  Definition power_last (pair : candidates S) : dispatch_stage W args (option S) S O E :=
    Stage (λ x w, modulus_slot _ _ _ _ model pair w x.2) one_slot power_invoke.
  Definition power_finish (x : args) := reject_power model x.1.1 x.1.2 x.2.

  Definition power_stages := run_stage power_first (λ _,
    run_stage power_pair_stage (λ pair, run_stage (power_last pair) (λ _, power_finish))).

  Lemma power_stages_exact x y z : power_stages (x,y,z) = power_call model how x y z.
  Proof. unfold power_stages, power_first. by destruct how. Qed.
End Power.
