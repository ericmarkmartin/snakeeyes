From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionTyping ExpressionBoundary ExpressionFrame FrameControl FrameSteps FrameOpenTyping
  FrameStackRuns FrameBody FrameResults OperandSort SortOperands SortProgress SortCheck SortServices.

Section Typing.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Local Notation scope := (runtime_layout table inputs).
  Local Notation obligations := (services api table inputs γ heap roots).

  Definition typing_for policy :=
    match policy with
    | AtomicCalls => expression_typed api table inputs γ heap roots
    | SharedCalls => frame_typed api table inputs γ heap roots
    end.

  (* One induction proves the standalone and open-frame rules. All
     aliasing and exception effects remain in the action relations,
     independently of the sort expected by the continuation. *)
  Theorem inspect_typed policy code stack w s :
    inspect_code scope code (sort_of <$> stack) = Some [s] ->
    obligations policy stack code w ->
    typing_for policy (λ out _, result_has_sort s out) stack code w.
  Proof.
    induction code as [|op code IH] in stack,w |- *.
    - destruct stack as [|v [|x xs]]; try done. intros [= <-] _.
      destruct policy; by constructor.
    - cbn [inspect_code]. destruct (inspect_op _ _ _) as [next|] eqn:Hop; last done.
      intros Hsort [Hservice Hrest].
      have Hnext v after (Hrun : instruction_effect api table inputs op stack w (Returned v) after) :
        typing_for policy (λ out _, result_has_sort s out)
          (v :: drop (arity op) stack) code after.
      { apply IH; last by apply Hrest. by rewrite (next_sorts _ _ _ _ _ _ _ _ _ Hop Hrun). }
      have Hsupport := service_support _ _ _ _ _ _ _ _ _ _ _ Hop Hservice.
      destruct policy.
      + constructor; [by destruct Hsupport as [Hok|[Hbad _]]|done|done].
      + constructor; [destruct Hsupport as [Hok|[_ Hrequest]]; [by left|by right]|done|done].
  Qed.

  Corollary check_typed policy code w s :
    check_result scope code = Some s ->
    obligations policy [] code w ->
    typing_for policy (λ out _, result_has_sort s out) [] code w.
  Proof. intros Hsort. apply inspect_typed. by apply check_result_iff. Qed.
End Typing.

Section Standalone.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.

  Theorem analyzed_typed statement s code w :
    analyze_return table locals statement = Some (s,code) ->
    services api table locals.*2 γ heap roots AtomicCalls [] code w ->
    expression_typed api table locals.*2 γ heap roots (λ out _, result_has_sort s out) [] code w.
  Proof.
    intros Hcheck. apply analyze_return_iff in Hcheck as [_ Hsort].
    exact (check_typed _ _ _ _ _ _ AtomicCalls _ _ _ Hsort).
  Qed.
End Standalone.

Section Frame.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation m := (stack_semantics (mixed choose (frame_participant api bodies) native)).
  Local Notation actual := (replace_calls api (call m)).

  (* This gives precisely the open premise consumed by the shared
     stack linker. The concrete call semantics supplies the exit
     relation for all completed calls of this particular frame. *)
  Theorem analyzed_on_stack key fn xs w code :
    analyze_frame (bodies key) (length xs) = Some code ->
    Forall (live (heap w)) (body_roots (bodies key)) ->
    services actual (body_pool (bodies key)) (body_inputs xs) γ heap
      (private_roots extra) SharedCalls [] code w ->
    stack_frame_ready actual bodies m γ heap extra key fn xs w.
  Proof.
    intros Hcheck Hlive Hservices. apply analyze_frame_iff in Hcheck as [Hcode Hsort].
    exists code. split; first done. split; first done.
    eapply frame_reachable.
    - exact (check_typed _ _ _ _ _ _ SharedCalls _ _ _ Hsort Hservices).
    - intros [v|e] after n Hkind Hrun.
      + destruct v as [x|z]; last done. exists (Returned x). split; first done.
        apply executed_python. by exists code, n.
      + exists (Raised e). split; first done. apply executed_python. by exists code, n.
  Qed.
End Frame.
