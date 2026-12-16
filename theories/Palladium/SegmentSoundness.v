From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionFrame ExpressionEntry FrameControl FrameOperands FrameSteps FrameOpenTyping Segment SegmentWP.

Section Soundness.
  Context {W Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable ks : list (B + K)%type.
  Variable Φ : api_result Id Id -> iProp Σ.
  Local Notation effective := (replace_calls api (call m)).

  Local Notation p := (mixed (resolve m) python native).
  Local Notation wp := (stack_wp p δ).
  Local Notation run_body stack code :=
    (wp (Executing (inl (embed_code seg (FrameCode table inputs (Evaluating stack code)))) ks) Φ).
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation incoming := (input_roots table inputs).
  Local Notation calls :=
    (call_spec m (physical δ (graph_runtime heap γ id extra)) (root γ) (stack_call p δ)).

  (* All well-formed invocations use the implementation stack. Even
     when reusing an old expression derivation, no call is discharged
     by running the specified relation as a substitute for the body. *)
  Lemma wp_segment_instruction stack op code w :
    frame_support effective table inputs γ heap policy stack op w ->
    calls -∗ token (w,None) -∗ frame (active stack) w None -∗
    segment_next api python seg native m γ δ heap extra table inputs ks Φ stack op code w -∗
    run_body stack (op :: code).
  Proof.
    intros [Hsupport|(f & xs & rest & -> & ->)]; last by apply wp_segment_request.
    destruct (at_invocation (Evaluating stack (op :: code))) eqn:Hcall.
    - destruct op as [| | | | |argc| | |]; try discriminate.
      destruct (decode_request argc stack) as [[[f xs] rest]|] eqn:Hd.
      + apply decoded_operands in Hd as [-> ->]. by apply wp_segment_request.
      + iIntros "_ _ Hframe _". iApply (sequential_update (stack_sequence p) δ).
        iMod (Hsupport with "Hframe") as "[%Hen _]".
        rewrite request_effect Hd in Hen. by destruct Hen as (out & after & Hbad).
    - iIntros "_ Ht Hframe Hnext".
      iApply (wp_segment_ordinary with "[] Ht Hframe Hnext"); first done. by iApply Hsupport.
  Qed.

  Variable post : expression_result Id -> W -> Prop.

  (* An initializer may save a scalar as well as an object. Its
     continuation receives the completed frame, the exact result
     occurrence and all the original local roots. *)
  Definition segment_return :=
    (∀ r after, ⌜post r after⌝ -∗ token (after,pending r) -∗
      frame (result_roots r ++ incoming) after (pending r) -∗
      wp (Executing (inl (embed_code seg (FrameCode table inputs (Complete r)))) ks) Φ)%I.

  Theorem segment_typed_wp stack code w :
    frame_typed effective table inputs γ heap policy post stack code w ->
    calls -∗ token (w,None) -∗ frame (active stack) w None -∗ segment_return -∗
    run_body stack code.
  Proof.
    induction 1 as [v w Hpost|stack op code w Hsupport Hnext IH Hfailed].
    - iIntros "_ Ht Hframe Hreturn". iApply (wp_segment_result with "Ht"). iIntros "Ht".
      iEval (rewrite /active_roots /= app_nil_r) in "Hframe".
      by iApply ("Hreturn" $! (Returned v) w with "[//] Ht Hframe").
    - iIntros "#Hcalls Ht Hframe Hreturn".
      iApply (wp_segment_instruction _ _ _ _ Hsupport with "Hcalls Ht Hframe").
      iIntros (r after Ha) "Ht Hframe".
      destruct r as [v|e].
      + have Hsplit : active stack =
          stack_roots (take (arity op) stack) ++ active (drop (arity op) stack).
        { by rewrite /active_roots app_assoc -stack_roots_app take_drop. }
        iEval (rewrite Hsplit) in "Hframe".
        iMod (release_temporaries γ heap policy (value_roots v) _ _ after None
          with "Hframe") as "Hframe".
        iModIntro. iApply (IH v after Ha with "Hcalls Ht [Hframe] Hreturn").
        by rewrite /active_roots /= -app_assoc.
      + iMod (release_temporaries γ heap policy [e] (stack_roots stack) incoming after (Some e)
          with "Hframe") as "Hframe".
        iModIntro. iApply ("Hreturn" $! (Raised e) after with "[] Ht Hframe").
        iPureIntro. by apply Hfailed.
  Qed.
End Soundness.
