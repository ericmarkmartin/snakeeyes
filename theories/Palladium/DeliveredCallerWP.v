From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants
  ExceptionDelivery.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP CallerWP
  Expression ExpressionMachine ExpressionEffects ExpressionFrame FrameControl FrameDeliverySteps
  FrameCaller DeliveryWP.

Section Frames.
  Context {W Id Frame Native A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable native : participant W Id Id (option Native) A B.
  Variable d : delivery W Id Task.
  Local Notation python := (@frame_participant string String.string_dec W Id Frame api bodies).
  Local Notation p := (mixed choose (delivering d python) native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation start c ks := (Executing (inl (inl c)) ks).
  Local Notation entry := (stack_call p δ).
  Local Notation reply := (frame_reply (W:=W) (Id:=Id) δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_exact_frame c σ op u ks Φ :
    let act := prepare_delivery d σ.2 op in
    frame_exact api c σ op u ->
    token σ -∗
    (token (u,indicator act) -∗ wp (transfer (map_command inl inl act) ks) Φ) -∗
    wp (start c ks) Φ.
  Proof.
    iIntros (act [Hstep Hall]) "Ht Hk".
    iApply (wp_delivery_source choose python native d δ _ _ σ with "Ht").
    { by exists op,u. }
    iIntros (cmd v H). apply Hall in H as [-> ->]. iIntros "Ht". iModIntro.
    by iApply "Hk".
  Qed.

  Lemma wp_delivered_load table inputs op v stack code w ks Φ :
    arity op = 0 -> perform api table inputs op [] = succeed v ->
    token (w,None) -∗
    (token (w,None) -∗ wp (start (FrameCode table inputs (Evaluating (v :: stack) code)) ks) Φ) -∗
    wp (start (FrameCode table inputs (Evaluating stack (op :: code))) ks) Φ.
  Proof.
    intros Hl Hv. exact (wp_exact_frame _ _ _ _ _ _
      (frame_load_at api table inputs op v stack code w Hl Hv)).
  Qed.

  Lemma wp_delivered_reply table inputs r w ks Φ :
    token (w,pending r) -∗
    (token (w,pending r) -∗ wp (Returning r ks) Φ) -∗
    wp (start (FrameCode table inputs (Complete (tagged_exit ObjectValue r))) ks) Φ.
  Proof. exact (wp_exact_frame _ _ _ _ _ _ (frame_answer_at api table inputs r w)). Qed.

  (* A suspended frame forwarding a callee's error does not run
     delivery again. Its saved operands have already been consumed. *)
  Lemma wp_delivered_forward table inputs r w ks Φ :
    token (w,pending r) -∗
    (token (w,pending r) -∗ wp (Returning r ks) Φ) -∗
    wp (Returning r (inl (FrameSave table inputs [] []) :: ks)) Φ.
  Proof.
    iIntros "Ht Hk". iApply (wp_resume p δ with "Ht"). iIntros "Ht".
    destruct r as [x|e].
    - iApply (wp_exact_frame _ _ _ _ _ _ (frame_return_at api table inputs (ObjectValue x) w)
        with "Ht"). iIntros "Ht".
      by iApply (wp_delivered_reply _ _ (Returned x) w with "Ht Hk").
    - by iApply (wp_delivered_reply _ _ (Raised e) w with "Ht Hk").
  Qed.

  Theorem wp_delivered_caller f fn x key code w post :
    choose f [fn;x] w = PythonFrame key -> bodies key = caller_body code ->
    token (w,None) -∗
    (token (w,None) -∗ run entry (fn,[x]) (reply post)) -∗
    run entry (f,[fn;x]) (reply post).
  Proof.
    iIntros (Hsel Hbody) "Ht Hcall". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ w with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    cbn [mixed begin_body start_mixed launch delivering frame_participant].
    rewrite Hbody (start_lowered _ _ _ (lower_caller code fn x)).
    iApply (wp_delivered_load _ _ _ (ObjectValue fn) with "Ht"); [done|done|]. iIntros "Ht".
    iApply (wp_delivered_load _ _ _ (ObjectValue x) with "Ht"); [done|done|]. iIntros "Ht".
    iApply (wp_exact_frame _ _ _ _ _ _ (frame_request_at api _ _ fn [x] [] [] w) with "Ht").
    iIntros "Ht". iPoseProof ("Hcall" with "Ht") as "H". iApply "H".
    iIntros (r) "Hr". iDestruct "Hr" as (u) "[Ht Hpost]".
    iApply (wp_delivered_forward _ _ r u with "Ht"). iIntros "Ht".
    iApply "Hk". iExists u. by iFrame.
  Qed.
End Frames.
