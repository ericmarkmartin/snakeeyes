From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameOperands FrameProjection SortServices SortProjection.

Section Sites.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable policy : call_policy.
  Local Notation run api := (instruction_effect api table inputs).
  Local Notation projected := (projects_code view valid steady high low table inputs policy).
  Local Notation site := (site_projects view valid steady high low table inputs policy).

  Lemma project_local i x stack rest v :
    inputs !! i = Some x ->
    projected (x::stack) rest v ->
    projected stack (ReadLocal i::rest) v.
  Proof.
    intros Hi Hrest. split; first by apply load_projects.
    intros y t Hrun. change (option_effect (E:=Id) (inputs !! i) v (Returned y) t) in Hrun.
    rewrite Hi in Hrun. by destruct Hrun as [[= ->] ->].
  Qed.

  Lemma project_head op stack rest v r t :
    site op stack ->
    effect_at (run low op stack) v r t ->
    match r with
    | Returned y => projected (y :: drop (arity op) stack) rest t
    | Raised _ => True
    end ->
    projected stack (op::rest) v.
  Proof.
    intros Hop Hrun Hrest. split; first done.
    intros y u Hr. by apply Hrun in Hr as [<- <-].
  Qed.

  (* Use exact effects where they are available. This is optional,
     especially for a shared call that may never come back. *)
  Lemma site_at op stack :
    (∀ v, valid v -> ∃ out t,
      effect_at (run high op stack) (view v) out (view t) ∧
      effect_at (run low op stack) v out t ∧
      valid t ∧ (needs_service policy op = true -> steady v t)) ->
    site op stack.
  Proof.
    intros Hat. unfold site_projects. destruct (needs_service policy op).
    - intros v Hv. destruct (Hat v Hv) as (out & t & Ha & Hb & Ht & Hsteady).
      split; first by intros _; exists out, t; apply Hb.
      intros r u Hr. apply Hb in Hr as [-> ->].
      split; [by apply Ha|by split; last apply Hsteady].
    - intros v r t Hv Hr. destruct (Hat v Hv) as (out & u & Ha & Hb & Hu & _).
      destruct (proj1 (Hb _ _) Hr) as [-> ->]. split; [by apply Ha|done].
  Qed.
End Sites.

(* For the stack link it suffices to compare the invoked callable
   and the evaluated argument list. Other callees may be absent. *)
Lemma site_request {W V Id} view (valid : V -> Prop) steady
    (high : expression_runtime W Id) (low : expression_runtime V Id)
    table inputs f xs rest :
  (∀ v out t, valid v -> call_object low f xs v out t ->
    call_object high f xs (view v) out (view t) ∧ valid t) ->
  site_projects view valid steady high low table inputs SharedCalls
    (InvokeObject (length xs)) (request_operands f xs rest).
Proof.
  intros H v r t Hv. rewrite !request_effect operands_decoded !lift_value_exact.
  intros (out & Hcall & ->). destruct (H v out t Hv Hcall) as [Ha Ht].
  split; last done. by exists out.
Qed.
