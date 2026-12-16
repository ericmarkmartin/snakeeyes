From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionBoundary ExpressionTyping ExpressionFrame FrameControl FrameOpenTyping FrameSteps
  FrameBody OperandSort SortProgress SortCheck SortServices SortTyping.

Section Reuse.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Local Notation typed := (typing_for api table inputs γ heap roots).
  Local Notation required := (services api table inputs γ heap roots).

  (* Existing semantic proofs, even those with stronger identity or
     mutation postconditions, supply the checker's obligations. This
     direction does not require the syntax to have passed any check. *)
  Lemma typed_services calls post stack code w :
    typed calls post stack code w -> required calls stack code w.
  Proof.
    destruct calls; cbn [typing_for]; intros Htyped; induction Htyped as
      [v w Hv|stack op code w Hsupport _ IH Herror]; try done.
    split; last done. destruct Hsupport as [Howned|(f & xs & rest & -> & _)]; done.
  Qed.

  Theorem services_iff_typed calls stack code w s :
    inspect_code (runtime_layout table inputs) code (sort_of <$> stack) = Some [s] ->
    (required calls stack code w <-> ∃ post, typed calls post stack code w).
  Proof.
    intros Hcheck. split.
    - intros Hservices. exists (λ out _, result_has_sort s out).
      by apply inspect_typed.
    - intros [post Htyped]. by eapply typed_services.
  Qed.
End Reuse.

Section Frames.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation policy := (private_roots extra).

  Lemma ready_services interface (m : call_semantics W Id Id Frame Native) key f xs w code :
    analyze_frame (bodies key) (length xs) = Some code ->
    stack_frame_ready interface bodies m γ heap extra key f xs w ->
    Forall (live (heap w)) (body_roots (bodies key)) ∧
      services interface (body_pool (bodies key)) (body_inputs xs) γ heap policy
        SharedCalls [] code w.
  Proof.
    intros Hcheck (c & Hcode & Hlive & Htyped).
    apply analyze_frame_iff in Hcheck as [Heq _]. rewrite Hcode in Heq.
    injection Heq as <-. split; first done.
    exact (typed_services _ _ _ _ _ _ SharedCalls _ _ _ _ Htyped).
  Qed.

  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation m := (stack_semantics (mixed choose (frame_participant api bodies) native)).
  Local Notation actual := (replace_calls api (call m)).

  Theorem readiness_iff key f xs w code :
    analyze_frame (bodies key) (length xs) = Some code ->
    (stack_frame_ready actual bodies m γ heap extra key f xs w <->
     Forall (live (heap w)) (body_roots (bodies key)) ∧
       services actual (body_pool (bodies key)) (body_inputs xs) γ heap policy
         SharedCalls [] code w).
  Proof.
    intros Hcheck. split.
    - by apply ready_services.
    - intros [Hroots Hservices]. by apply (analyzed_on_stack api bodies choose native
        γ heap extra key f xs w code).
  Qed.
End Frames.
