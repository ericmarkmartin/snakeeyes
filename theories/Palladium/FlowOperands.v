From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionBoundary SortServices SegmentOperands Flow FlowTyping FlowServices.

(* A straight suffix with no external operations apart from stack
   calls needs no per-site service proofs. The sort checker, linker
   and ordinary frame ownership obligations still apply. *)
Fixpoint call_only_path (path : routes) : Prop :=
  match path with
  | ExitRoute code => service_sites SharedCalls code = []
  | BindRoute code rest => service_sites SharedCalls code = [] ∧ call_only_path rest
  | TestRoute _ _ _ => False
  end.

Section Rules.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation roots := (private_roots extra).
  Local Notation support := (supports_expression γ heap roots).
  Local Notation summary := (segment_summary api table γ heap roots).

  Lemma call_only_services boolean path inputs w :
    call_only_path path ->
    route_services api boolean table γ heap roots SharedCalls path inputs w.
  Proof.
    induction path as [c|c rest IH|c yes IHy no IHn] in inputs,w |- *.
    - apply no_services.
    - intros [Hc Hr]. split; [by apply no_services|intros; by apply IH].
    - done.
  Qed.

  Lemma summary_operation inputs prefix vs op w Q :
    loads api table inputs prefix vs -> arity op = length vs ->
    (needs_service SharedCalls op = true ->
      ⊢ support (input_roots table inputs) w (perform api table inputs op vs)) ->
    (∀ v t, perform api table inputs op vs w (Returned v) t -> Q v t) ->
    summary inputs (prefix ++ [op]) w Q.
  Proof.
    intros Hprefix Hn Hsvc HQ. split.
    - by eapply operand_services.
    - intros v t Hrun. apply HQ. by eapply loads_segment.
  Qed.

  Lemma summary_exact inputs prefix vs op w r t :
    loads api table inputs prefix vs -> arity op = length vs ->
    (needs_service SharedCalls op = true ->
      ⊢ support (input_roots table inputs) w (perform api table inputs op vs)) ->
    effect_at (perform api table inputs op vs) w r t ->
    summary inputs (prefix ++ [op]) w (λ v u, Returned v = r ∧ u = t).
  Proof.
    intros Hprefix Hn Hsvc Hrun.
    eapply summary_operation; [exact Hprefix|done|done|]. intros v u. by rewrite Hrun.
  Qed.
End Rules.
