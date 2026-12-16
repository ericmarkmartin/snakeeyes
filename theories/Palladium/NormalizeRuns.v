From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution Participants OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame SortCheck
  FrameControl FrameSteps LocalFrame Block BlockControl BlockCheck BlockRuns BlockSingle
  Normalize NormalizeEval NormalizeCheck.

(* The two participants use different private frame and return address
   formats. Their shared interface reports effects, identity and pending
   errors and permits arbitrary reentry through a supplied participant. *)
Section Open.
  Context `{EqDecision Name} {W Id : Type}.
  Variable b : expression_body Name Id.
  Variable api : expression_runtime W Id.

  Theorem normalized_execution xs w out after :
    is_Some (analyze_frame b (length xs)) ->
    (block_execution (normalize_body b) api xs w out after <->
     frame_execution b api xs w out after).
  Proof.
    intros Hcheck. pose proof (proj2 (normalized_object b _) Hcheck) as [program Hprogram].
    destruct Hcheck as [code Hcode].
    apply analyze_frame_iff in Hcode as [Hframe _].
    apply object_block_iff in Hprogram as [Hblock _].
    rewrite -block_single_execution /block_execution normalized_source
      Hblock lower_single Hframe. cbn [evaluate_block evaluate_bindings].
    naive_solver.
  Qed.
End Open.

Section Mixed.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation python := (frame_participant api bodies).
  Local Notation blocks := (block_participant api (λ k, normalize_body (bodies k))).
  Local Notation original := (stack_semantics (mixed choose python native)).
  Local Notation normalized := (stack_semantics (mixed choose blocks native)).
  Hypothesis Hchecked : ∀ f xs w key, choose f xs w = PythonFrame key ->
    is_Some (analyze_frame (bodies key) (length xs)).

  Theorem normalized_dispatch calls f xs w r t :
    local_dispatch choose blocks native calls f xs w r t <->
    local_dispatch choose python native calls f xs w r t.
  Proof.
    unfold local_dispatch. destruct (choose f xs w) as [key|key|] eqn:H; try done.
    change (local_entry blocks calls key f xs w r t <-> local_entry python calls key f xs w r t).
    rewrite local_block_entry local_frame. by apply normalized_execution, (Hchecked f xs w).
  Qed.

  (* Least completed executions in either direction. In particular, no
     finite bound on callback nesting and no termination assumption. *)
  Theorem normalized_calls f xs w r t :
    call normalized f xs w r t <-> call original f xs w r t.
  Proof.
    split.
    - refine (call_induction choose blocks native (call original) _ f xs w r t).
      intros g ys u out after H. apply completed_fixpoint. by apply normalized_dispatch.
    - refine (call_induction choose python native (call normalized) _ f xs w r t).
      intros g ys u out after H. apply completed_fixpoint. by apply normalized_dispatch.
  Qed.
End Mixed.
