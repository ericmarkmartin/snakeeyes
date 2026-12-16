From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameOperands.

(* The public world contains everything visible to the frame. A
   binding may also maintain private state, with its own admissible
   states and a relation describing changes on non-call steps. *)
Definition ordinary (op : instruction) :=
  match op with InvokeObject _ => False | _ => True end.

Section Relations.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.

  (* Every concrete step projects. If the abstract operation makes
     progress, the concrete instruction needs at least one successor.
     No surjectivity hypothesis on the set of abstract results. *)
  Definition projects_operation {A} (op : effect W A Id) (op' : effect V A Id) :=
    ∀ v, valid v ->
      ((∃ r u, op (view v) r u) -> ∃ r t, op' v r t) ∧
      (∀ r t, op' v r t -> op (view v) r (view t) ∧ valid t ∧ steady v t).

  (* A nested call is executed by the shared stack. It may diverge,
     or change private state arbitrarily while maintaining validity.
     Its own implementation proof handles progress and ownership. *)
  Definition projects_calls (abstract : positional W Id Id) (concrete : positional V Id Id) :=
    ∀ f xs v r t, concrete f xs v r t -> valid v ->
      abstract f xs (view v) r (view t) ∧ valid t.

  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.

  Record frame_projection := FrameProjection {
    ordinary_projection : ∀ table inputs op stack, ordinary op ->
      projects_operation (instruction_effect high table inputs op stack)
        (instruction_effect low table inputs op stack);
    nested_projection : projects_calls (call_object high) (call_object low)
  }.

  Variable H : frame_projection.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation action api := (instruction_effect api table inputs).

  (* A malformed invocation has no successor in either world. It is
     not made into an admissible request by the change of binding. *)
  Lemma operation_or_request op stack :
    projects_operation (action high op stack) (action low op stack) ∨
    ∃ f xs rest, op = InvokeObject (length xs) ∧ stack = request_operands f xs rest.
  Proof.
    destruct op as [| | | | |argc| | |]; try by left; apply (ordinary_projection H).
    destruct (decode_request argc stack) as [[[f xs] rest]|] eqn:Hd.
    - apply decoded_operands in Hd as [-> ->]. right. by exists f, xs, rest.
    - left. rewrite !request_effect Hd. intros v _. unfold impossible_effect. naive_solver.
  Qed.

  Lemma project_instruction op stack v r t :
    valid v -> action low op stack v r t ->
    action high op stack (view v) r (view t) ∧ valid t.
  Proof.
    intros Hv. destruct (operation_or_request op stack) as [Hstep|(f & xs & rest & -> & ->)].
    - intros Hr. destruct (proj2 (Hstep _ Hv) _ _ Hr) as (Ha & Ht & _). done.
    - rewrite !request_effect operands_decoded !lift_value_exact.
      intros (out & Hcall & ->).
      destruct (nested_projection H _ _ _ _ _ Hcall Hv) as [Ha Ht].
      split; last done. by exists out.
  Qed.
End Relations.
