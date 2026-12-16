From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody FrameProjection FrameReadiness StackWP SortCheck
  BlockControl Normalize NormalizeRuns NormalizeOpen.

Section Projection.
  Context `{EqDecision Name} {W V Frame Other Native C K : Type} {Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable choose : Id -> list Id -> V -> destination Frame Native.
  Variable api : expression_runtime V Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant V Id Id (option Native) C K.
  Variable high : call_semantics W Id Id Frame Other.
  Local Notation direct := (stack_semantics (mixed choose (frame_participant api bodies) native)).
  Local Notation p := (mixed choose (block_participant api (λ k, normalize_body (bodies k))) native).
  Local Notation m := (stack_semantics p).
  Hypothesis Hchecked : ∀ f xs v k, choose f xs v = PythonFrame k ->
    is_Some (analyze_frame (bodies k) (length xs)).

  (* A native participant may project its calls one way only. Project
     completed block calls through the original frame dispatcher.
     The intermediate world includes every private component. *)
  Lemma normalized_calls_project :
    projects_calls view valid (call high) (call direct) ->
    projects_calls view valid (call high) (call m).
  Proof.
    intros Hproject f xs v r t Hrun Hvalid.
    apply Hproject; last done. by apply (normalized_calls api bodies choose native Hchecked).
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state V Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).

  (* Only the frame implementation changes. The native entry proves
     its own open body against the same linked call contract, which can
     immediately reenter a generated frame. *)
  Theorem normalized_projection (public : expression_runtime W Id) steady :
    frame_projection view valid steady public (replace_calls api (call direct)) ->
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    (∀ v, private v None -∗ ⌜valid v⌝) ->
    (∀ k f xs v, choose f xs v = PythonFrame k -> valid v ->
      stack_frame_ready public bodies high γ heap extra k f xs (view v)) ->
    ⊢ □ ∀ k, call_spec m runtime (root γ) (stack_call p δ) -∗
       body_spec m runtime (root γ) (PythonFrame k) (stack_body p δ (PythonFrame k)).
  Proof.
    intros Hproject Hprivate Hvalid Hready.
    apply (normalized_open choose api bodies native γ graph resources δ valid).
    - iIntros (v) "[_ Hp]". by iApply Hvalid.
    - exact Hchecked.
    - intros k f xs v Hsel Hv.
      apply (extend_stack_frame view valid steady public api bodies choose native γ
        heap extra private Hproject Hprivate high k f xs v Hv). by apply Hready.
  Qed.
End Projection.
