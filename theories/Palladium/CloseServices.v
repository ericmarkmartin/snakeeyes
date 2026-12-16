From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop
  CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionCompiler ExpressionOwnership ExpressionBoundary ExpressionFrame FrameSteps SortServices
  SegmentEffect Block BlockCheck BlockControl BlockTyping BlockBody BlockProgram
  CloseArgument CloseArguments CloseCheck.

Section Sites.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable policy : call_policy.
  Local Notation sites table := (block_services api table γ heap roots policy).

  Lemma capture_constant table inputs i x w :
    constants table !! i = Some x ->
    effect_at (segment_effect api table inputs [LoadConstant i]) w (Returned (ObjectValue x)) w.
  Proof.
    intros Hi r t.
    have Hiff := segment_possible api table inputs [LoadConstant i] w
      (λ v u, v = r ∧ u = t).
    change (observe_effect Possible (option_effect (ObjectValue <$> constants table !! i)) w
      (λ v u, Returned v = r ∧ u = t) (λ e u, Raised e = r ∧ u = t) <->
      ∃ v u, segment_effect api table inputs [LoadConstant i] w v u ∧ v = r ∧ u = t) in Hiff.
    rewrite Hi in Hiff. cbn [fmap option_fmap option_map option_effect] in Hiff.
    rewrite observe_success in Hiff. naive_solver.
  Qed.

  Lemma capture_sites table inputs i x program w :
    constants table !! i = Some x ->
    (sites table (SaveCode [LoadConstant i] program) inputs w <->
      sites table program (ObjectValue x :: inputs) w).
  Proof.
    intros Hi. have Hload := capture_constant table inputs i x w Hi. split.
    - intros [_ Hnext]. apply Hnext. by apply Hload.
    - intros Htail. split; first by apply no_services.
      intros v t Hr. by apply Hload in Hr as [[= ->] ->].
  Qed.

  Context `{EqDecision Name}.
  Implicit Types b closed : local_block Name Id.

  (* The extra instructions draw their roots directly from the
     constant pool. This remains true when slots coincide, and
     when some captured object is also supplied as an argument. *)
  Theorem closed_services b slots captured closed xs program w :
    close_arguments b slots = Some (captured,closed) ->
    (sites (body_pool (returning closed)) (close_program slots program) (body_inputs xs) w <->
     sites (body_pool (returning b)) program (body_inputs (captured ++ xs)) w).
  Proof.
    induction slots as [|i slots IH] in b,captured,program |- *; first by intros [= <- <-].
    intros Hc. apply close_more in Hc as (x & mid & vs & Hx & Hrest & ->).
    destruct (close_pool _ _ _ _ Hx) as (Hpool & _ & Hi).
    cbn [close_program]. by rewrite (IH _ _ _ Hrest) Hpool (capture_sites _ _ _ _ _ _ Hi).
  Qed.
End Sites.

Section Entry.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation python := (block_participant api bodies).
  Local Notation m := (stack_semantics (mixed choose python native)).
  Local Notation actual := (replace_calls api (call m)).

  Theorem closed_on_stack key f xs w b slots captured program :
    close_arguments b slots = Some (captured,bodies key) ->
    object_block b (length (captured ++ xs)) = Some program ->
    Forall (live (heap w)) (body_roots (returning b)) ->
    block_services actual (body_pool (returning b)) γ heap (private_roots extra)
      SharedCalls program (body_inputs (captured ++ xs)) w ->
    block_ready actual bodies m γ heap extra key f xs w.
  Proof.
    intros Hclose Hcheck Hlive Hservices.
    apply (block_on_stack choose api bodies native γ heap extra key f xs w
      (close_program slots program)).
    - by rewrite (closed_object _ _ _ _ _ Hclose) -length_app Hcheck.
    - by rewrite (proj2 (proj2 (close_tables _ _ _ _ Hclose))).
    - by apply (closed_services _ _ _ _ _ _ _ _ _ _ _ _ Hclose).
  Qed.
End Entry.
