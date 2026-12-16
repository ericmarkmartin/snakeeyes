From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop Participants CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame Block BlockControl BlockRuns
  SortCheck Normalize NormalizeRuns Flow FlowCompiler FlowControl FlowRuns.

Section Transfer.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.

  Lemma straight_execution (b : local_block Name Id) xs w out t :
    flow_execution (Flow.from_block b) api boolean xs w out t <->
    block_execution b api xs w out t.
  Proof.
    rewrite /flow_execution /block_execution straight_preserves lower_straight.
    by rewrite fmap_is_Some.
  Qed.

End Transfer.

Section Calls.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> local_block Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation original := (block_participant api bodies).
  Local Notation target := (flow_participant api boolean (Flow.from_block ∘ bodies)).
  Local Notation before := (stack_semantics (mixed choose original native)).
  Local Notation after := (stack_semantics (mixed choose target native)).

  Lemma straight_dispatch calls f xs w out t :
    local_dispatch choose target native calls f xs w out t <->
    local_dispatch choose original native calls f xs w out t.
  Proof.
    unfold local_dispatch. destruct (choose f xs w) as [k|n|]; try done.
    change (local_entry target calls k f xs w out t <-> local_entry original calls k f xs w out t).
    rewrite local_flow_entry local_block_entry. apply straight_execution.
  Qed.

  (* Replacing the participant also works when callbacks reenter any
     frame. The native participant and its private code need no edits. *)
  Theorem straight_calls f xs w out t :
    call after f xs w out t <-> call before f xs w out t.
  Proof.
    split.
    - refine (call_induction choose target native (call before) _ f xs w out t).
      intros g ys u r z Hrun. apply completed_fixpoint. by apply straight_dispatch.
    - refine (call_induction choose original native (call after) _ f xs w out t).
      intros g ys u r z Hrun. apply completed_fixpoint. by apply straight_dispatch.
  Qed.
End Calls.

Section Normalized.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation lowered := (flow_participant api boolean (Flow.from_block ∘ normalize_body ∘ bodies)).

  Theorem straight_expression_calls f xs w out t :
    (∀ g ys u k, choose g ys u = PythonFrame k ->
      is_Some (analyze_frame (bodies k) (length ys))) ->
    (call (stack_semantics (mixed choose lowered native)) f xs w out t <->
     call (stack_semantics (mixed choose (FrameControl.frame_participant api bodies) native))
       f xs w out t).
  Proof.
    intros Hcheck. rewrite (straight_calls api boolean (normalize_body ∘ bodies)).
    by apply normalized_calls.
  Qed.
End Normalized.
