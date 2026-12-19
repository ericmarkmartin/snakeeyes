From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants
  ExceptionDelivery.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP CallerWP
  Expression ExpressionMachine ExpressionEffects ExpressionFrame FrameControl FrameDeliverySteps
  FrameCaller DeliveryWP DeliveredCallerWP.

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

  Definition delivery_post (r : api_result Id Id) (w : W) (Q : W -> Prop) :=
    match r with
    | Returned _ => Q w
    | Raised e => delivery_safe d (begin_delivery d e) w Q
    end.

  (* The producer hands off its resources immediately after the
     operation. On failure those resources remain suspended while
     the binding completes delivery in the updated world. *)
  Lemma wp_delivered_final table inputs op stack w r after Q ks Φ post :
    at_invocation (Evaluating stack [op]) = false ->
    arity op = List.length stack ->
    effect_at (instruction_effect api table inputs op stack) w (tagged_exit ObjectValue r) after ->
    delivery_post r after Q ->
    token (w,None) -∗
    (|==> ∀ u, ⌜Q u⌝ -∗ post r u) -∗
    (∀ out, reply post out -∗ wp (Returning out ks) Φ) -∗
    wp (start (FrameCode table inputs (Evaluating stack [op])) ks) Φ.
  Proof.
    iIntros (Hplain Hlen Hact Hsafe) "Ht Hcommit Hk".
    have Hop := frame_operation_at api table inputs stack op [] w _ _ Hplain Hact.
    iApply (wp_exact_frame choose api bodies native d δ _ _ _ _ _ _ Hop with "Ht").
    iIntros "Ht". iApply (sequential_update (stack_sequence p) δ).
    iMod "Hcommit" as "Hpost". iModIntro. destruct r as [x|e].
    - rewrite /expression_next /= Hlen drop_all.
      iApply (wp_exact_frame choose api bodies native d δ _ _ _ _ _ _
        (frame_return_at api table inputs (ObjectValue x) after) with "Ht").
      iIntros "Ht".
      iApply (wp_delivered_reply choose api bodies native d δ _ _ (Returned x) after with "Ht").
      iIntros "Ht". iApply "Hk". iExists after. iFrame. by iApply "Hpost".
    - iApply (wp_delivery choose python native d δ _ e _ after _ Q _ Hsafe with "Ht").
      iIntros (u Hu) "Ht".
      iApply (wp_delivered_reply choose api bodies native d δ _ _ (Raised e) u with "Ht").
      iIntros "Ht". iApply "Hk". iExists u. iFrame. by iApply "Hpost".
  Qed.

  Theorem wp_delivered_attribute f xs key receiver name x k w r after Q post :
    let table := body_pool (bodies key) in let inputs := body_inputs xs in
    choose f xs w = PythonFrame key ->
    lower_frame (bodies key) xs = Some [receiver;name;LookupAttribute] ->
    arity receiver = 0 -> perform api table inputs receiver [] = succeed (ObjectValue x) ->
    arity name = 0 -> perform api table inputs name [] = succeed (ObjectValue k) ->
    effect_at (lookup_field api x k) w r after -> delivery_post r after Q ->
    token (w,None) -∗ (|==> ∀ u, ⌜Q u⌝ -∗ post r u) -∗
    run entry (f,xs) (reply post).
  Proof.
    iIntros (table inputs Hsel Hcode Hr Hx Hn Hk Hact Hsafe) "Ht Hpost".
    iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ w with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    cbn [mixed begin_body start_mixed launch delivering frame_participant].
    rewrite (start_lowered _ _ _ Hcode).
    iApply (wp_delivered_load choose api bodies native d δ _ _ _ _ _ _ _ _ _ Hr Hx with "Ht").
    iIntros "Ht".
    iApply (wp_delivered_load choose api bodies native d δ _ _ _ _ _ _ _ _ _ Hn Hk with "Ht").
    iIntros "Ht".
    iApply (wp_delivered_final _ _ _ _ w r after Q _ _ post with "Ht Hpost Hk");
      [done|done| |done].
    exact (lift_value_at _ _ _ _ _ Hact).
  Qed.
End Frames.
