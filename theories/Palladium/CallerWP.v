From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  ParticipantWP Expression ExpressionMachine ExpressionFrame ExpressionEffects ExpressionCalls
  FrameControl FrameSteps FrameCaller FrameThunk.

Section Dispatch.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).

  Lemma wp_dispatch_one f xs w ks Φ :
    token (w,None) -∗
    (token (w,None) -∗ stack_wp p δ (Executing (begin_body p (select p f xs w) f xs) ks) Φ) -∗
    stack_wp p δ (Dispatching f xs ks) Φ.
  Proof.
    iIntros "Ht Hk". iApply (sequential_lift (stack_sequence p) δ _ (w,None) with "Ht").
    { do 2 eexists. apply EnterBody. }
    iIntros (q τ Hstep) "Ht".
    change (stack_step p (Dispatching f xs ks) (w,None) q τ) in Hstep.
    inversion Hstep; subst. iModIntro. by iApply "Hk".
  Qed.
End Dispatch.

Section Caller.
  Context {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation python := (frame_participant api bodies).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation progress := (wp_python_step choose python native δ).
  Local Notation start table inputs term :=
    (Executing (inl (FrameCode table inputs term))).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_frame_load table inputs op v stack code w ks Φ :
    arity op = 0 -> perform api table inputs op [] = succeed v ->
    token (w,None) -∗
    (token (w,None) -∗ wp (start table inputs (Evaluating (v :: stack) code) ks) Φ) -∗
    wp (start table inputs (Evaluating stack (op :: code)) ks) Φ.
  Proof.
    iIntros (Harity Heffect) "Ht Hk".
    have Hordinary : at_invocation (Evaluating stack (op :: code)) = false by destruct op.
    have Haction : instruction_effect api table inputs op stack = succeed v.
    { rewrite /instruction_effect Harity /=. exact Heffect. }
    iApply (progress _ _ (w,None) with "Ht").
    { do 2 eexists. apply FrameContinue; first done.
      apply (InvokeStep api table inputs stack op code w (Returned v) w).
      by rewrite Haction. }
    iIntros (act u Hmove) "Ht".
    apply ordinary_frame in Hmove as (q & err & Hstep & ->); last done.
    apply invoke_step in Hstep as (out & after & Hin & -> & Heq).
    rewrite Haction in Hin. destruct Hin as [-> ->]. injection Heq as <- <-.
    rewrite /expression_next Harity /=. iModIntro. by iApply "Hk".
  Qed.

  Lemma wp_frame_local table inputs i v stack code w ks Φ :
    inputs !! i = Some v ->
    token (w,None) -∗
    (token (w,None) -∗ wp (start table inputs (Evaluating (v :: stack) code) ks) Φ) -∗
    wp (start table inputs (Evaluating stack (ReadLocal i :: code)) ks) Φ.
  Proof.
    intros Hv. apply wp_frame_load; first done. by rewrite /perform Hv.
  Qed.

  Lemma wp_frame_constant table inputs i x stack code w ks Φ :
    constants table !! i = Some x ->
    token (w,None) -∗
    (token (w,None) -∗ wp (start table inputs (Evaluating (ObjectValue x :: stack) code) ks) Φ) -∗
    wp (start table inputs (Evaluating stack (LoadConstant i :: code)) ks) Φ.
  Proof.
    intros Hv. apply wp_frame_load; first done. by rewrite /perform Hv.
  Qed.

  Lemma wp_frame_answer table inputs w r ks Φ :
    token (w,pending r) -∗
    (token (w,pending r) -∗ wp (Returning r ks) Φ) -∗
    wp (start table inputs (Complete (tagged_exit ObjectValue r)) ks) Φ.
  Proof.
    iIntros "Ht Hk". iApply (progress _ _ (w,pending r) with "Ht").
    { do 2 eexists. apply FrameRespond. }
    iIntros (act u Hmove) "Ht". apply respond_unique in Hmove as [-> ->].
    iModIntro. by iApply "Hk".
  Qed.

  Lemma wp_frame_forward table inputs w r ks Φ :
    token (w,pending r) -∗
    (token (w,pending r) -∗ wp (Returning r ks) Φ) -∗
    wp (Returning r (inl (FrameSave table inputs [] []) :: ks)) Φ.
  Proof.
    iIntros "Ht Hk". iApply (wp_resume p δ with "Ht"). iIntros "Ht".
    destruct r as [x|e].
    - iApply (progress _ _ (w,None) with "Ht").
      { do 2 eexists. apply FrameContinue; first done. apply ReturnStep. }
      iIntros (act u Hmove) "Ht".
      apply ordinary_frame in Hmove as (q & err & Hstep & ->); last done.
      inversion Hstep; subst. iModIntro.
      by iApply (wp_frame_answer _ _ _ (Returned x) with "Ht Hk").
    - by iApply (wp_frame_answer _ _ _ (Raised e) with "Ht Hk").
  Qed.

  Local Notation entry := (stack_call p δ).
  Definition frame_reply (post : api_result Id Id -> W -> iProp Σ) r :=
    (∃ after, token (after,pending r) ∗ post r after)%I.

  Lemma wp_forward_request table inputs fn xs w post ks Φ :
    token (w,None) -∗
    (token (w,None) -∗ run entry (fn,xs) (frame_reply post)) -∗
    (∀ r, frame_reply post r -∗ wp (Returning r ks) Φ) -∗
    wp (start table inputs
      (Evaluating (request_operands fn xs []) [InvokeObject (length xs)]) ks) Φ.
  Proof.
    iIntros "Ht Hcall Hk".
    iApply (progress _ _ (w,None) with "Ht").
    { do 2 eexists. apply (FrameRequest _ _ _ fn xs [] []). }
    iIntros (act after Hmove) "Ht".
    apply (request_unique _ _ _ fn xs [] []) in Hmove as [-> ->].
    iModIntro. iPoseProof ("Hcall" with "Ht") as "H".
    iApply "H". iIntros (r) "H". iDestruct "H" as (u) "[Ht Hpost]".
    iApply (wp_frame_forward _ _ u with "Ht"). iIntros "Ht".
    iApply "Hk". iExists u. by iFrame.
  Qed.

  (* A rule for one checked Python frame calling an arbitrary verified
     body. The postcondition may carry linear resources through the
     suspended caller. The callable can change the world or raise. *)
  Theorem wp_forward_caller f fn x key code w post :
    choose f [fn;x] w = PythonFrame key ->
    bodies key = caller_body code ->
    token (w,None) -∗
    (token (w,None) -∗ run entry (fn,[x]) (frame_reply post)) -∗
    run entry (f,[fn;x]) (frame_reply post).
  Proof.
    iIntros (Hsel Hbody) "Ht Hcall". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ w with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    cbn [mixed begin_body start_mixed launch frame_participant]. rewrite Hbody.
    rewrite (start_lowered _ _ _ (lower_caller code fn x)).
    iApply (wp_frame_local _ _ _ (ObjectValue fn) with "Ht"); first done. iIntros "Ht".
    iApply (wp_frame_local _ _ _ (ObjectValue x) with "Ht"); first done. iIntros "Ht".
    by iApply (wp_forward_request _ _ fn [x] with "Ht Hcall Hk").
  Qed.

  Theorem wp_forward_thunk f fn x key code w post :
    choose f [] w = PythonFrame key ->
    bodies key = thunk_body code fn x ->
    token (w,None) -∗
    (token (w,None) -∗ run entry (fn,[x]) (frame_reply post)) -∗
    run entry (f,[]) (frame_reply post).
  Proof.
    iIntros (Hsel Hbody) "Ht Hcall". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ w with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    cbn [mixed begin_body start_mixed launch frame_participant]. rewrite Hbody.
    rewrite (start_lowered _ _ _ (lower_thunk code fn x)).
    iApply (wp_frame_constant _ _ _ fn with "Ht"); first done. iIntros "Ht".
    iApply (wp_frame_constant _ _ _ x with "Ht"); first done. iIntros "Ht".
    by iApply (wp_forward_request _ _ fn [x] with "Ht Hcall Hk").
  Qed.
End Caller.
