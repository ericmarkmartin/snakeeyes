From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame Block
  BlockControl BlockForced StackWP ForcedSteps ForcedStack ForcedFrame CloseArguments.

Section Prefix.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (block_participant api bodies) native).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation entry table inputs program ks :=
    (Executing (inl (begin_segments table inputs program)) ks).

  Lemma force_capture_constant table inputs i x program ks w :
    constants table !! i = Some x ->
    trace 3 (entry table inputs (SaveCode [LoadConstant i] program) ks) (w,None)
      (entry table (ObjectValue x :: inputs) program ks) (w,None).
  Proof.
    intros Hi. eapply force_python.
    { eapply unique_segment. eapply unique_instruction with
        (out:=Returned (ObjectValue x)) (after:=w); first done.
      change (effect_at (E:=Id) (option_effect (ObjectValue <$> constants table !! i)) w
        (Returned (ObjectValue x)) w). by rewrite Hi. }
    eapply force_python; first (eapply unique_segment; apply unique_result).
    eapply force_python; first apply unique_store.
    exact (ForcedDone _ _ _).
  Qed.

  Lemma force_captures table slots captured xs program ks w :
    Forall2 (λ i x, constants table !! i = Some x) slots captured ->
    trace (3 * length slots)
      (entry table (body_inputs xs) (close_program slots program) ks) (w,None)
      (entry table (body_inputs (captured ++ xs)) program ks) (w,None).
  Proof.
    induction 1 as [|i x slots captured Hi _ IH] in program |- *; first constructor.
    replace (3 * length (i :: slots)) with (3 * length slots + 3) by (cbn; lia).
    eapply forced_append; first exact (IH (SaveCode [LoadConstant i] program)).
    exact (force_capture_constant table (body_inputs (captured ++ xs)) i x program ks w Hi).
  Qed.

  (* Three local transitions per capture, with no call or change
     of world. The original code starts in the exact frame expected
     by its body proof. *)
  Theorem force_closed_entry key f xs w ks b slots captured :
    choose f xs w = PythonFrame key ->
    close_arguments b slots = Some (captured,bodies key) ->
    is_Some (lower_block b (captured ++ xs)) ->
    trace (S (3 * length slots)) (Dispatching f xs ks) (w,None)
      (Executing (inl (start_block b (captured ++ xs))) ks) (w,None).
  Proof.
    intros Hchoose Hclose [program Hcode]. apply force_dispatch.
    cbn [select begin_body mixed]. rewrite Hchoose. cbn [start_mixed launch block_participant].
    have Hlower := closed_lower _ _ _ _ xs Hclose. rewrite Hcode in Hlower.
    rewrite (block_lowered _ _ _ Hlower) (block_lowered _ _ _ Hcode)
      (proj1 (proj2 (close_tables _ _ _ _ Hclose))).
    by apply force_captures, (close_values _ _ _ _ Hclose).
  Qed.
End Prefix.
