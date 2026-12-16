From stdpp Require Import list.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionInterop ExpressionCompiler ExpressionOwnership SortServices SegmentEffect
  SegmentOperands Flow FlowTyping.

Section Rules.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Local Notation needs inputs := (services api table inputs γ heap roots SharedCalls []).
  Local Notation run inputs := (segment_effect api table inputs).

  (* Only a successful return proceeds to the following instruction.
     Errors still have to satisfy the service's ownership protocol. *)
  Definition segment_summary inputs code w (Q : datum Id -> W -> Prop) :=
    needs inputs code w ∧ ∀ v t, run inputs code w (Returned v) t -> Q v t.

  Lemma loaded_services inputs code vs :
    loads api table inputs code vs -> service_sites SharedCalls code = [].
  Proof.
    induction 1 as [|op code v vs Hpure _ _ _ IH]; first done.
    destruct op; try done.
  Qed.

  Lemma summary_loaded inputs code w v :
    loads api table inputs code [v] ->
    segment_summary inputs code w (λ x t, x = v ∧ t = w).
  Proof.
    intros Hload. split; first by apply no_services; eapply loaded_services.
    intros x t Hrun.
    have Hr : stack_return api table inputs Possible (code ++ []) [] w
        (λ z u, z = Returned x ∧ u = t).
    { rewrite app_nil_r. apply segment_possible. by exists (Returned x),t. }
    rewrite /stack_return (loads_run _ _ _ _ _ _ _ _ _ _ Hload) in Hr.
    by destruct Hr as [[= ->] ->].
  Qed.

  Lemma summary_call inputs prefix f xs w :
    loads api table inputs prefix (ObjectValue <$> (f :: xs)) ->
    segment_summary inputs (prefix ++ [InvokeObject (length xs)]) w
      (λ v t, ∃ x, v = ObjectValue x ∧ call_object api f xs w (Returned x) t).
  Proof.
    intros Hload. split.
    - apply no_services. induction Hload as [|op code v vs Hpure _ _ _ IH]; first done.
      destruct op; try done.
    - intros v t Hrun.
      have Hlen : arity (InvokeObject (length xs)) = length (ObjectValue <$> (f :: xs))
        by rewrite length_fmap.
      pose proof (loads_segment _ _ _ _ _ _ _ _ _ Hload Hlen Hrun) as Hcall.
      change (call_effect api (ObjectValue f) (ObjectValue <$> xs) w (Returned v) t) in Hcall.
      rewrite /call_effect as_objects_values lift_value_exact in Hcall.
      destruct Hcall as ([x|e] & Hcall & Htag); last done. injection Htag as ->. by exists x.
  Qed.

  Variable boolean : Id -> option bool.
  Local Notation sites := (route_services api boolean table γ heap roots SharedCalls).

  Lemma require_binding inputs code rest w Q :
    segment_summary inputs code w Q ->
    (∀ v t, Q v t -> sites rest (v :: inputs) t) ->
    sites (BindRoute code rest) inputs w.
  Proof.
    intros [Hops Hrun] Hnext. split; first done.
    intros v t Hv. apply Hnext. by apply Hrun.
  Qed.

  Lemma require_decision inputs code yes no w Q :
    segment_summary inputs code w Q ->
    (∀ v t, Q v t -> ∃ bit, branch_bit boolean v = Some bit ∧
      sites (select_arm bit yes no) inputs t) ->
    sites (TestRoute code yes no) inputs w.
  Proof.
    intros [Hops Hrun] Hnext. split; first done.
    intros v t Hv. destruct (Hnext v t (Hrun _ _ Hv)) as (bit & Hbit & Hok).
    rewrite /classified Hbit. by destruct bit.
  Qed.
End Rules.
