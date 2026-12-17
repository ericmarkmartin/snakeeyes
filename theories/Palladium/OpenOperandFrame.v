From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionBoundary ExpressionLower ExpressionDepth ExpressionOperandFrame FrameControl
  FrameOpenTyping FrameExpression.

(* The open rule also admits instructions that suspend the current
   Python frame. Earlier operands become part of the saved stack,
   leaving the callee and argument occurrences unchanged. *)
Section Open.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation check := (frame_support api table inputs γ heap (private_roots extra)).
  Local Notation typed := (frame_typed api table inputs γ heap (private_roots extra)).
  Variable post : expression_result Id -> W -> Prop.
  Variable earlier : list (datum Id).
  Variable suffix : list instruction.

  Lemma frame_support_below stack op w :
    arity op ≤ length stack -> check stack op w -> check (stack ++ earlier) op w.
  Proof.
    intros Hdepth [Hservice|(f & xs & rest & -> & ->)].
    - left. rewrite (local_instruction api table inputs earlier op stack Hdepth)
        /active_roots stack_roots_app -app_assoc.
      iApply (support_middle with "[]"). iApply Hservice.
    - right. exists f,xs,(rest ++ earlier). by rewrite /request_operands app_assoc.
  Qed.

  Definition resume_below (out : expression_result Id) t :=
    match out with
    | Returned v => typed post (v::earlier) suffix t
    | Raised e => post (Raised e) t
    end.

  Theorem open_operand_frame pre stack code w :
    typed pre stack code w ->
    depth_after code (length stack) = Some 1 ->
    (∀ out after, pre out after -> resume_below out after) ->
    typed post (stack ++ earlier) (code ++ suffix) w.
  Proof.
    intros Htyped. induction Htyped as [v w Hv|stack op code w Hsup _ IH Herr].
    - intros _ Hpost. exact (Hpost _ _ Hv).
    - cbn [depth_after]. case_bool_decide as Hop; last done. intros Hdepth Hpost.
      have Hact := local_instruction api table inputs earlier op stack Hop.
      constructor; first by apply frame_support_below.
      + intros v t Hrun. rewrite Hact in Hrun. rewrite (drop_app_le _ _ _ Hop).
        apply (IH v t Hrun); last done. by rewrite /= length_drop.
      + intros e t Hrun. rewrite Hact in Hrun. exact (Hpost _ _ (Herr e t Hrun)).
  Qed.

  Corollary open_subexpression_frame `{EqDecision Name} (layout : layout Name) e code pre w :
    emit_expression layout e = Some code ->
    typed pre [] code w ->
    (∀ out after, pre out after -> resume_below out after) ->
    typed post earlier (code ++ suffix) w.
  Proof.
    intros Hcode Htyped Hpost. apply (open_operand_frame pre [] code w Htyped).
    - exact (expression_depth _ _ _ Hcode 0).
    - done.
  Qed.
End Open.

Section Reopen.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation policy := (private_roots extra).

  (* Return to named source rules with the exact semantic
     postcondition proved on an empty operand stack. *)
  Corollary open_typed_operand e code w summary stack
      (k : datum Id -> W -> Prop) (fail : Id -> W -> Prop) :
    emit_expression (frame_layout table locals) e = Some code ->
    frame_typed api table locals.*2 γ heap policy summary [] code w ->
    (∀ v after, summary (Returned v) after -> k v after) ->
    (∀ err after, summary (Raised err) after -> fail err after) ->
    open_expression api table locals γ heap policy e stack w k fail.
  Proof.
    intros Hcode Htyped Hpass Herr body suffix post Hbody Hnext Hraise.
    rewrite Hcode in Hbody. injection Hbody as <-.
    eapply open_subexpression_frame; [exact Hcode|exact Htyped|].
    intros [v|err] u Hout; [by apply Hnext, Hpass|by apply Hraise, Herr].
  Qed.
End Reopen.
