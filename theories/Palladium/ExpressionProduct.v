From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine FrameSteps.

(* An expression runtime can share a machine with another participant.
   Its own primitives thread the participant's private state unchanged.
   A host may replace calls with the actual shared dispatcher. *)
Definition extend_effect {W Id A S} (action : effect W A Id) : effect (W * S) A Id :=
  λ w out u, action w.1 out u.1 ∧ u.2 = w.2.

Definition extends_effect {W Id A S} (op : effect W A Id) (op' : effect (W * S) A Id) :=
  ∀ w s r u t, op' (w,s) r (u,t) <-> op w r u ∧ t = s.

Definition extend_expression {W Id} (S : Type) (api : expression_runtime W Id) :=
  ExpressionRuntime (W:=W*S) (λ name, extend_effect (resolve_global api name))
    (λ x name, extend_effect (lookup_field api x name))
    (λ f xs, extend_effect (call_object api f xs)) (scalar_bound api)
    (λ x, extend_effect (raw_length api x)) (λ z, extend_effect (wrap_integer api z)).

Lemma extend_value {W Id A S} (op : effect W A Id) (op' : effect (W * S) A Id)
    (tag : A -> datum Id) :
  extends_effect op op' -> extends_effect (lift_value tag op) (lift_value tag op').
Proof.
  intros H w s out u t. rewrite !lift_value_exact. split.
  - intros (r & Hrun & ->). apply H in Hrun as [Hrun ->]. split; last done. by exists r.
  - intros [(r & Hrun & ->) ->]. exists r. split; last done. by apply H.
Qed.

Lemma extend_option {W Id A S} (v : option A) :
  extends_effect (option_effect (W:=W) (E:=Id) v) (option_effect (W:=W*S) v).
Proof.
  intros w s out u t. destruct v; simpl; last by unfold impossible_effect; naive_solver.
  unfold succeed. split; first by intros [-> [= -> ->]]. by intros [[-> ->] ->].
Qed.

Section Operations.
  Context {W Id S : Type}.
  Variable api : expression_runtime W Id.
  Variable calls : Id -> list Id -> effect (W * S) Id Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation ext := (replace_calls (extend_expression S api) calls).

  (* Only instructions capable of making nested calls require an
     assumption about the dispatcher. An ordinary attribute lookup,
     for example, needs no agreement on the outcome of any Call. *)
  Definition compatible_operation op : Prop :=
    match op with
    | InvokeObject _ => ∀ f xs, extends_effect (call_object api f xs) (calls f xs)
    | _ => True
    end.

  Lemma extend_operation op args :
    compatible_operation op ->
    extends_effect (perform api table inputs op args) (perform ext table inputs op args).
  Proof.
    intros H. destruct op; destruct args as [|v [|k [|x xs]]];
      cbn [perform]; try apply extend_option; try (by intros w s out u t; unfold impossible_effect; naive_solver).
    all: try by intros w s out u t; unfold succeed; split; [intros [-> [= -> ->]]|intros [[-> ->] ->]].
    all: unfold global_effect, attribute_effect, call_effect, measure_effect, wrap_effect;
      repeat case_match; try (by intros w s out u t; unfold impossible_effect; naive_solver).
    all: apply extend_value; first [apply H|by intros w s out u t].
  Qed.

  Lemma extend_instruction op stack :
    compatible_operation op ->
    extends_effect (instruction_effect api table inputs op stack)
      (instruction_effect ext table inputs op stack).
  Proof.
    intros H. unfold instruction_effect. case_decide; first by apply extend_operation.
    intros w s out u t. unfold impossible_effect. naive_solver.
  Qed.
End Operations.
