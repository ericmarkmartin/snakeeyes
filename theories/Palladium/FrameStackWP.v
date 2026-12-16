From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Ownership RootList Size Contract Effects Methods Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP ParticipantWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionInterop ExpressionFrame FrameControl FrameOperands FrameSteps.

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
    iIntros "Ht Hk". iApply (wp_python_step _ _ _ _ _ _ (w,None) with "Ht").
    { do 2 eexists. eapply FrameContinue; [done|apply ReturnStep]. }
    iIntros (act after Hact) "Ht".
    apply (ordinary_frame api table inputs [v] [] _ _ _ eq_refl) in Hact as (q & err & Hmove & ->).
    inversion Hmove; subst. iModIntro. by iApply "Hk".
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
    iIntros (Hordinary) "Hsupport Ht Hframe Hnext".
    iApply (sequential_update (stack_sequence p) δ).
    iMod ("Hsupport" with "Hframe") as "[%Hen Hafter]". iModIntro.
    iApply (wp_python_step _ _ _ _ _ _ (w,None) with "Ht").
    { destruct Hen as (out & after & Ha). do 2 eexists.
      apply (proj1 (frame_independent api (call m) _ _ _ _)).
      eapply FrameContinue; first exact Hordinary. by apply InvokeStep. }
    iIntros (act after Hact) "Ht".
    apply (proj2 (frame_independent api (call m) _ _ _ _)) in Hact.
    apply (ordinary_frame effective table inputs stack (op :: code) _ _ _ Hordinary) in Hact as (q & err & Hmove & ->).
    apply invoke_step in Hmove as (r & next & Ha & -> & [= -> ->]).
    iMod ("Hafter" $! r next with "[//]") as "Hframe".
    by iApply ("Hnext" $! r next with "[//] Ht Hframe").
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
    iIntros (stack op) "#Hcall Ht Hframe Hnext".
    iApply (wp_python_step _ _ _ _ _ _ (w,None) with "Ht").
    { do 2 eexists. apply FrameRequest. }
    iIntros (act after Hact) "Ht".
    apply (request_unique _ _ _ f xs rest code w) in Hact as [-> ->].
    have Hheld : active stack = rev (f :: xs) ++ active rest.
    { by rewrite /stack /request_operands /active_roots stack_roots_app ordered_roots -app_assoc. }
    iEval (rewrite Hheld expose_ledger list_roots_app reverse_loans list_roots_cons) in "Hframe".
    iDestruct "Hframe" as "[Hcore [[Hf Hxs] Hrest]]".
    iPoseProof ("Hcall" $! f xs w with "Hf Hxs [$Ht $Hcore]") as "Hrun".
    iModIntro. iApply ("Hrun" $! (inl (FrameSave table inputs rest code) :: ks) Φ).
    iIntros (out) "H".
    iDestruct "H" as (actual Ha) "((Hf & Hargs & Hr) & Ht & Hcore)".
    iApply (wp_resume p δ (inl (FrameSave table inputs rest code)) ks actual out with "Ht").
    iIntros "Ht". iApply (sequential_update (stack_sequence p) δ).
    iPoseProof (finish_loan γ heap extra out (active stack) actual
      with "Hcore [Hf Hargs Hrest] Hr") as "Hframe".
    { rewrite Hheld list_roots_app reverse_loans list_roots_cons. by iFrame. }
    have Hmove : action op stack w (tagged_exit ObjectValue out) actual.
    { rewrite /op /stack request_effect operands_decoded lift_value_exact. by exists out. }
    have Hpending : pending (tagged_exit ObjectValue out) = pending out by destruct out.
    iEval (rewrite -Hpending) in "Ht Hframe".
    iMod ("Hnext" $! (tagged_exit ObjectValue out) actual with "[//] Ht Hframe") as "Hwp".
    iModIntro. cbn [resume_body mixed resume_mixed restore frame_participant].
    rewrite (request_resume f xs). done.
  Qed.
End Steps.
