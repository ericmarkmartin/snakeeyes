From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionCompiler FrameControl FrameSteps FrameCompression ParticipantSum Segment StackPrefix.

Section Prefix.
  Context {W Id L A B Frame Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable host : participant W Id Id L A B.
  Variable seg : segment api host.
  Variable p : procedures W Id Id Frame Native C K.
  Variable part : participant_embedding host (program_part p).
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable ks : list K.
  Local Notation actual := (replace_calls api (call (stack_semantics p))).
  Local Notation here frame := (member_code part (embed_code seg frame)).
  Local Notation slot saved := (member_slot part (embed_save seg saved)).
  Local Notation current q := (Executing (here (FrameCode table inputs q)) ks).
  Local Notation run stack code := (current (Evaluating stack code)).
  Local Notation saved stack code := (slot (FrameSave table inputs stack code)).

  Lemma segment_request f xs rest code w :
    stack_step p (run (request_operands f xs rest) (InvokeObject (length xs)::code))
      (w,None) (Dispatching f xs (saved rest code::ks)) (w,None).
  Proof.
    apply (BodyStep p _ ks _ (Request f xs (saved rest code)) w).
    apply (member_step part). exists (Request f xs (embed_save seg (FrameSave table inputs rest code))).
    split; last done. apply (segment_move seg). exists (Request f xs (FrameSave table inputs rest code)).
    split; [apply FrameRequest|done].
  Qed.

  (* A complete inner call, including a possibly effectful native
     component, expands to steps of the mixed stack. *)
  Lemma segment_expand stack code σ next τ :
    expression_step actual table inputs (Evaluating stack code) σ next τ ->
    stack_prefix p (run stack code) σ (current next) τ.
  Proof.
    intros Hstep%expand_step.
    inversion Hstep as [c s q err u Hmove|c s f xs k t v u Hmove Hcall]; subst;
      apply frame_independent in Hmove.
    - apply prefix_one, (BodyStep p _ ks _ (Continue (here _) err) u).
      apply (member_step part). eexists (Continue (embed_code seg _) err). split; last done.
      apply (segment_move seg). eexists (Continue _ err). split; [exact Hmove|done].
    - eapply prefix_step; first apply (BodyStep p _ ks _ (Request f xs (slot k)) t).
      + apply (member_step part). exists (Request f xs (embed_save seg k)). split; last done.
        apply (segment_move seg). exists (Request f xs k). done.
      + have Hprefix := prefix_resume p f xs t v u (slot k) ks Hcall.
        change (resume_body p (slot k) v) with
          (restore (program_part p) (slot k) v) in Hprefix.
        by rewrite member_resume segment_restore in Hprefix.
  Qed.

  (* Stop immediately before an arbitrary suffix. The preceding
     operands are still represented by the values in [vs]. *)
  Theorem segment_prefix code suffix stack w vs t :
    stack_eval actual table inputs Possible code stack w
      (λ values u, values = vs ∧ u = t) (λ _ _, False) ->
    stack_prefix p (run stack (code ++ suffix)) (w,None) (run vs suffix) (t,None).
  Proof.
    induction code as [|op code IH] in stack,w |- *.
    - intros [-> ->]. apply prefix_done.
    - intros ([v|e] & u & Hrun & Hrest); last done.
      eapply prefix_then; last exact (IH (v :: drop (arity op) stack) u Hrest).
      exact (segment_expand _ _ _ _ _
        (InvokeStep actual table inputs stack op (code ++ suffix) w (Returned v) u Hrun)).
  Qed.
End Prefix.
