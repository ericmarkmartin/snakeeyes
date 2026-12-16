From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Ownership RootList Size Contract Effects Methods Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP ParticipantWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionInterop ExpressionFrame FrameControl FrameOperands FrameSteps Segment SegmentWP.

Section Steps.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable ks : list (frame_save Id + K)%type.
  Variable Φ : api_result Id Id -> iProp Σ.

  Local Notation python := (frame_participant api bodies).
  Local Notation p := (mixed (resolve m) python native).
  Local Notation wp := (stack_wp p δ).
  Local Notation execute q := (wp (Executing (inl (FrameCode table inputs q)) ks) Φ).
  Local Notation run_body stack code := (execute (Evaluating stack code)).
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation action := (instruction_effect effective table inputs).
  Local Notation calls := (call_spec m (physical δ core) (root γ) (stack_call p δ)).

  Lemma wp_frame_respond out w :
    token (w,pending out) -∗
    (token (w,pending out) ==∗ wp (Returning out ks) Φ) -∗
    execute (Complete (tagged_exit ObjectValue out)).
  Proof.
    iIntros "Ht Hk".
    iApply (wp_python_step _ _ _ _ _ _ (w,pending out) with "Ht").
    { do 2 eexists. apply FrameRespond. }
    iIntros (act after Hact) "Ht". apply respond_unique in Hact as [-> ->].
    by iApply "Hk".
  Qed.

  Lemma wp_frame_result v w :
    token (w,None) -∗
    (token (w,None) -∗ execute (Complete (Returned v))) -∗ run_body [v] [].
  Proof.
    exact (wp_segment_result api python (single_segment api bodies) native m δ
      table inputs ks Φ v w).
  Qed.

  (* The continuation receives the result loan before the operands
     are released. The same continuation applies after either a local
     operation or a full round trip through the shared call stack. *)
  Definition frame_next stack op code w :=
    (∀ r after, ⌜action op stack w r after⌝ -∗
      token (after,pending r) -∗ frame (result_roots r ++ active stack) after (pending r) ==∗
      execute (expression_next stack op code r))%I.

  Lemma wp_frame_ordinary stack op code w :
    at_invocation (Evaluating stack (op :: code)) = false ->
    supports_expression γ heap policy (active stack) w (action op stack) -∗
    token (w,None) -∗ frame (active stack) w None -∗ frame_next stack op code w -∗
    run_body stack (op :: code).
  Proof.
    exact (wp_segment_ordinary api python (single_segment api bodies) native m γ δ
      heap extra table inputs ks Φ stack op code w).
  Qed.

  (* Lend f and xs once, in source order. The remaining stack and
     locals stay rooted until the matching ResumeBody. An error
     returns through the same continuation with its indicator set. *)
  Lemma wp_frame_request f xs rest code w :
    let stack := request_operands f xs rest in
    let op := InvokeObject (length xs) in
    calls -∗ token (w,None) -∗ frame (active stack) w None -∗
    frame_next stack op code w -∗ run_body stack (op :: code).
  Proof.
    exact (wp_segment_request api python (single_segment api bodies) native m γ δ
      heap extra table inputs ks Φ f xs rest code w).
  Qed.
End Steps.
