From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionEntry ExpressionLower ExpressionBoundary FrameOpenTyping FrameExpression
  FrameArguments FrameOperations OpenOperandFrame GetterHeap GetterTyping DoubleRead.

Import Reads.

Section Frame.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable first : bool.
  Variables chooser read x : nat.
  Local Notation args := [chooser;read;x].
  Local Notation env := (body_locals (bodies first Both) args).
  Local Notation policy := (private_roots (access_extra γ)).
  Local Notation typed := (frame_typed (active first) table env.*2 γ access_heap policy).
  Local Notation invoke := (calls first read [x;6]).

  Lemma read_operand_typed w :
    typed (frame_result invoke w) [] operand w.
  Proof.
    eapply open_return with (e := access); first done.
    apply open_call. eapply open_local with (v := ObjectValue read); first done.
    apply open_argument. eapply open_local with (v := ObjectValue x); first done.
    apply open_argument. eapply open_literal with (x := 6) (key := read_key); first done.
    apply open_no_args. apply (invoke_objects _ _ [x;6]).
    - intros a t Hr. by exists (Returned a).
    - intros e t Hr. by exists (Raised e).
  Qed.

  (* Invoke this rule at either argument position, with no hypothesis
     about distinct identities or stability across the first call. *)
  Lemma read_operand_on stack w (k : datum nat -> access_state -> Prop) fail :
    (∀ y t, invoke w (Returned y) t -> k (ObjectValue y) t) ->
    (∀ e t, invoke w (Raised e) t -> fail e t) ->
    open_expression (active first) table env γ access_heap policy access stack w k fail.
  Proof.
    intros Hgood Hbad. eapply open_typed_operand; [|exact (read_operand_typed w)| |].
    - done.
    - intros v t ([y|e] & H & Hr); last done. injection H as ->. by apply Hgood.
    - intros e t ([y|err] & H & Hr); first done. injection H as ->. by apply Hbad.
  Qed.

  Theorem read_pair_typed w :
    typed (frame_result (read_pair first chooser read x) w) [] (lowered first Both) w.
  Proof.
    eapply open_return with (e := expression); first done.
    apply open_call. eapply open_local with (v := ObjectValue chooser); first done.
    apply open_argument, read_operand_on.
    - intros a mid Ha. apply open_argument, read_operand_on.
      + intros b ready Hb. apply open_no_args. apply (invoke_objects _ _ [a;b]).
        * intros v t Hv. exists (Returned v). split; first done.
          exists (Returned a),mid. split; first done. by exists (Returned b),ready.
        * intros e t He. exists (Raised e). split; first done.
          exists (Returned a),mid. split; first done. by exists (Returned b),ready.
      + intros e t He. exists (Raised e). split; first done.
        exists (Returned a),mid. split; first done. by exists (Raised e),t.
    - intros e t He. exists (Raised e). split; first done. by exists (Raised e),t.
  Qed.
End Frame.
