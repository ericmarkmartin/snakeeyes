From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP ParticipantWP CallerWP
  Expression ExpressionMachine ExpressionFrame ExpressionEffects FrameControl FrameSteps.

Section Return.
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
  Local Notation start table inputs term := (Executing (inl (FrameCode table inputs term))).

  (* All operands are consumed. Success takes a final ReturnStep and
     an exception exits directly, with the post-operation world. *)
  Lemma wp_final_effect table inputs op stack w r after ks Φ :
    at_invocation (Evaluating stack [op]) = false ->
    arity op = length stack ->
    effect_at (instruction_effect api table inputs op stack) w (tagged_exit ObjectValue r) after ->
    token (w,None) -∗
    (token (after,pending r) ==∗ wp (Returning r ks) Φ) -∗
    wp (start table inputs (Evaluating stack [op]) ks) Φ.
  Proof.
    iIntros (Hord Hlen Hact) "Ht Hk".
    iApply (progress _ _ (w,None) with "Ht").
    { do 2 eexists. apply FrameContinue; first done.
      apply (InvokeStep api table inputs stack op [] w (tagged_exit ObjectValue r) after).
      by apply Hact. }
    iIntros (act u Hmove) "Ht".
    apply ordinary_frame in Hmove as (q & err & Hstep & ->); last done.
    apply invoke_step in Hstep as (out & next & Hin & -> & Heq).
    apply Hact in Hin as [-> ->]. injection Heq as -> ->.
    iModIntro. destruct r as [x|e].
    - rewrite /expression_next Hlen drop_all.
      iApply (progress _ _ (after,None) with "Ht").
      { do 2 eexists. apply FrameContinue; first done. apply ReturnStep. }
      iIntros (step u Hmove) "Ht". apply ordinary_frame in Hmove as (q & err & Hstep & ->); last done.
      inversion Hstep; subst. iModIntro.
      iApply (wp_frame_answer _ _ _ _ _ _ _ _ (Returned x) with "Ht").
      iIntros "Ht". iApply (sequential_update (stack_sequence p) δ). by iApply "Hk".
    - iApply (wp_frame_answer _ _ _ _ _ _ _ _ (Raised e) with "Ht").
      iIntros "Ht". iApply (sequential_update (stack_sequence p) δ). by iApply "Hk".
  Qed.

  (* The loads may come from locals or rooted code tables. No
     assumption on name resolution is made outside this frame. *)
  Theorem wp_return_attribute f xs key receiver name x k w r after post :
    let table := body_pool (bodies key) in
    let inputs := body_inputs xs in
    choose f xs w = PythonFrame key ->
    lower_frame (bodies key) xs = Some [receiver;name;LookupAttribute] ->
    arity receiver = 0 -> perform api table inputs receiver [] = succeed (ObjectValue x) ->
    arity name = 0 -> perform api table inputs name [] = succeed (ObjectValue k) ->
    effect_at (lookup_field api x k) w r after ->
    token (w,None) -∗ (|==> post r after) -∗
    run (stack_call p δ) (f,xs) (frame_reply δ post).
  Proof.
    iIntros (table inputs Hsel Hcode Hr Hx Hn Hk Hact) "Ht Hpost".
    iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ w with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    cbn [mixed begin_body start_mixed launch frame_participant].
    rewrite (start_lowered _ _ _ Hcode).
    iApply (wp_frame_load choose api bodies native δ _ _ _ _ _ _ _ _ _ Hr Hx with "Ht").
    iIntros "Ht".
    iApply (wp_frame_load choose api bodies native δ _ _ _ _ _ _ _ _ _ Hn Hk with "Ht").
    iIntros "Ht".
    iApply (wp_final_effect _ _ _ _ w r after _ _ with "Ht"); [done|done| |].
    - exact (lift_value_at _ _ _ _ _ Hact).
    - iIntros "Ht". iMod "Hpost". iModIntro. iApply "Hk". iExists after. by iFrame.
  Qed.
End Return.
