From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  FrameControl OperandSort SortOperands.

(* A standalone expression must justify an atomic call through a
   total operation contract. A Python frame can issue a shared-stack
   request instead. Its nested call may safely run forever. *)
Inductive call_policy := AtomicCalls | SharedCalls.

Definition needs_service policy op :=
  match op with
  | ResolveGlobal | LookupAttribute | MeasureLength | MakeInteger => true
  | InvokeObject _ => match policy with AtomicCalls => true | SharedCalls => false end
  | ReadLocal _ | LoadConstant _ | LoadNameLiteral _ | LoadScalar _ => false
  end.

Fixpoint service_sites policy code :=
  match code with
  | [] => []
  | op::rest => if needs_service policy op then op :: service_sites policy rest
                else service_sites policy rest
  end.

Section Services.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable policy : call_policy.
  Local Notation action := (instruction_effect api table inputs).
  Local Notation scope := (runtime_layout table inputs).

  Definition owns_operation stack op w :=
    ⊢ supports_expression γ heap roots (active_roots table inputs stack) w (action op stack).

  (* A list of sites is only a summary. Each proof obligation uses the
     actual operand identities and current world at this point. No
     obligation follows an error or a call that never returns. *)
  Fixpoint services stack code w : Prop :=
    match code with
    | [] => True
    | op::rest =>
        (needs_service policy op = true -> owns_operation stack op w) ∧
        (∀ v after, action op stack w (Returned v) after ->
          services (v :: drop (arity op) stack) rest after)
    end.

  Lemma no_services stack code w :
    service_sites policy code = [] -> services stack code w.
  Proof.
    induction code as [|op code IH] in stack, w |- *; first done.
    cbn [service_sites services]. destruct (needs_service policy op); first done.
    intros Hnone. split; first done. intros. by apply IH.
  Qed.

  Lemma services_exact stack op code w out u :
    (needs_service policy op = true -> owns_operation stack op w) ->
    effect_at (action op stack) w out u ->
    match out with
    | Returned v => services (v :: drop (arity op) stack) code u
    | Raised _ => True
    end ->
    services stack (op :: code) w.
  Proof.
    intros Hresource Hexact Hrest. split; first done.
    intros v after Hrun. by apply Hexact in Hrun as [<- <-].
  Qed.

  (* Safe loads draw their roots directly from the frame. No extra
     user service for a local, a code pool slot or a scalar literal. *)
  Lemma service_support stack op next w :
    inspect_op scope op (sort_of <$> stack) = Some next ->
    (needs_service policy op = true -> owns_operation stack op w) ->
    owns_operation stack op w ∨
    (policy = SharedCalls ∧ ∃ f xs rest,
      op = InvokeObject (length xs) ∧ stack = request_operands f xs rest).
  Proof.
    intros Hcheck Hservice.
    destruct (checked_operands _ _ _ _ _ Hcheck) as [Hidx Hshape].
    destruct op as [i|i|i| | |n|z| |]; try by left; apply Hservice.
    - left. destruct Hidx as [v Hi]. exact (supports_input γ heap roots table inputs stack w i v Hi).
    - left. destruct Hidx as [x Hi]. exact (supports_constant γ heap roots table inputs stack w i x Hi).
    - left. destruct Hidx as [x Hi]. exact (supports_name γ heap roots table inputs stack w i x Hi).
    - destruct policy; first by left; apply Hservice.
      destruct Hshape as (f & xs & rest & -> & ->). right. split; first done.
      by exists f, xs, rest.
    - left. apply (supports_value _ _ _ _ _ (ScalarValue z)). by intros x Hx; inversion Hx.
  Qed.
End Services.
