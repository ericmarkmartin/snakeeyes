From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine ExpressionOwnership
  ExpressionRefinement FrameResults OperandSort SortServices SortProgress SortTyping
  SegmentEffect Block BlockCompiler BlockCheck BlockProgress.

Section Typing.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable policy : call_policy.
  Local Notation scope inputs := (runtime_layout table inputs).
  Local Notation needs inputs := (services api table inputs γ heap roots policy []).
  Local Notation typed inputs := (typing_for api table inputs γ heap roots policy).
  Local Notation action := (segment_effect api table).

  (* For an initializer, only successful evaluations create a new
     local. The suffix may assume the full trace of the prefix. *)
  Fixpoint block_services program inputs w : Prop :=
    match program with
    | ReturnCode code => needs inputs code w
    | SaveCode code rest => needs inputs code w ∧
        ∀ v after, action inputs code w (Returned v) after ->
          block_services rest (v :: inputs) after
    end.

  Variable post : expression_result Id -> W -> Prop.

  Fixpoint segments_typed program inputs w : Prop :=
    match program with
    | ReturnCode code => typed inputs post [] code w
    | SaveCode code rest =>
        typed inputs
          (λ out, match out with
                  | Returned v => segments_typed rest (v :: inputs)
                  | Raised e => post (Raised e)
                  end) [] code w
    end.

  Lemma segment_typed inputs code w s Q :
    check_result (scope inputs) code = Some s ->
    needs inputs code w ->
    (∀ r t, result_has_sort s r -> action inputs code w r t -> Q r t) ->
    typed inputs Q [] code w.
  Proof.
    intros Hsort Hneeds Hpost.
    have Htyped := check_typed api table inputs γ heap roots policy code w s Hsort Hneeds.
    destruct policy.
    - eapply type_reachable; first exact Htyped.
      intros out after k Hs Hrun. by apply Hpost; last exists k.
    - eapply frame_reachable; first exact Htyped.
      intros out after k Hs Hrun. by apply Hpost; last exists k.
  Qed.

  Theorem check_segments_typed program inputs w s :
    check_segments (scope inputs) program = Some s ->
    block_services program inputs w ->
    (∀ r t, result_has_sort s r ->
      run_segments api table Possible program inputs w (λ out u, out = r ∧ u = t) -> post r t) ->
    segments_typed program inputs w.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *.
    - intros Hs Hservices Hpost. eapply segment_typed; [exact Hs|exact Hservices|].
      intros r t Hr Hrun. apply Hpost; first done.
      apply segment_possible. by exists r, t.
    - intros Hs [Hservices Hmore] Hpost.
      have Hcode := Hs. cbn [check_segments] in Hcode.
      apply bind_Some in Hcode as (k & Hk & _).
      eapply segment_typed; [exact Hk|exact Hservices|].
      intros [v|e] t _ Hrun.
      + apply (IH _ t (checked_tail _ _ _ _ _ _ _ _ _ Hs Hrun) (Hmore _ _ Hrun)).
        intros out u Hout Hu. apply Hpost; first done.
        apply segment_possible. by exists (Returned v), t.
      + apply Hpost; first done. apply segment_possible. by exists (Raised e), t.
  Qed.
End Typing.
