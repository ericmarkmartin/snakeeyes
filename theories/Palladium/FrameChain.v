From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionTyping FrameOpenTyping.

(* A subexpression with a single result can be verified separately,
   including by a preexisting proof about an atomic expression API.
   If the subexpression raises, the suffix is skipped. Otherwise it
   starts with the result on the stack, in the actual resulting world.
   Proving the suffix may itself require the linked call protocol. *)
Section Chain.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation typed := (frame_typed api table inputs γ heap policy).

  Definition frame_continuation suffix (out : expression_result Id) (w : W) :=
    match out with
    | Returned v => typed post [v] suffix w
    | Raised e => post (Raised e) w
    end.

  Lemma frame_prefix suffix pre stack code w :
    (∀ out after, pre out after -> frame_continuation suffix out after) ->
    typed pre stack code w ->
    typed post stack (code ++ suffix) w.
  Proof.
    intros Hpost Htyped. induction Htyped as [v w Hv|stack op code w Hsupport _ IH Herr].
    - exact (Hpost _ _ Hv).
    - simpl. constructor; try done. intros e after Hrun. exact (Hpost _ _ (Herr e after Hrun)).
  Qed.

  Lemma frame_chain stack code suffix w :
    expression_typed api table inputs γ heap policy (frame_continuation suffix) stack code w ->
    typed post stack (code ++ suffix) w.
  Proof.
    intros Htyped. eapply frame_prefix; last by apply reuse_expression, Htyped. done.
  Qed.
End Chain.
