From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionTyping FrameControl FrameOperands.

(* A call with evaluated operands can be justified by a shared stack
   contract supplied later. All other instructions still need their
   own resource protocol. An existing expression proof also suffices. *)
Section Typing.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation action := (instruction_effect api table inputs).

  Definition frame_support stack op w :=
    (⊢ supports_expression γ heap policy (active_roots table inputs stack) w (action op stack)) ∨
    (∃ f xs rest, op = InvokeObject (length xs) ∧ stack = request_operands f xs rest).

  Inductive frame_typed : list (datum Id) -> list instruction -> W -> Prop :=
  | FrameValue v w :
      post (Returned v) w -> frame_typed [v] [] w
  | FrameInstruction stack op code w :
      frame_support stack op w ->
      (∀ v after, action op stack w (Returned v) after ->
        frame_typed (v :: drop (arity op) stack) code after) ->
      (∀ e after, action op stack w (Raised e) after -> post (Raised e) after) ->
      frame_typed stack (op :: code) w.

  Lemma reuse_expression stack code w :
    expression_typed api table inputs γ heap policy post stack code w ->
    frame_typed stack code w.
  Proof. induction 1; constructor; try done. by left. Qed.

  Lemma frame_local stack code w i v :
    inputs !! i = Some v -> frame_typed (v :: stack) code w ->
    frame_typed stack (ReadLocal i :: code) w.
  Proof.
    intros Hi Hnext.
    have Ha : effect_at (action (ReadLocal i) stack) w (Returned v) w.
    { change (effect_at (E := Id) (option_effect (inputs !! i)) w (Returned v) w).
      rewrite Hi. by intros. }
    constructor.
    - left. exact (supports_input γ heap policy table inputs stack w i v Hi).
    - intros u after Hrun. apply Ha in Hrun as [[= ->] ->]. done.
    - intros e after Hrun. by apply Ha in Hrun as [Hbad _].
  Qed.

  (* This rule needs no independent transition binding for the callee.
     The linking proof must provide the actual call implementation. *)
  Lemma frame_invoke f xs stack code w :
    (∀ x after, call_object api f xs w (Returned x) after ->
      frame_typed (ObjectValue x :: stack) code after) ->
    (∀ e after, call_object api f xs w (Raised e) after -> post (Raised e) after) ->
    frame_typed (request_operands f xs stack) (InvokeObject (length xs) :: code) w.
  Proof.
    intros Hgood Hbad. constructor.
    - right. by exists f, xs, stack.
    - intros v after Ha. rewrite request_effect operands_decoded lift_value_exact in Ha.
      destruct Ha as ([x|e] & Hcall & Htag); last done. injection Htag as ->.
      have Hlen : arity (InvokeObject (length xs)) = length (ObjectValue <$> (f :: xs))
        by rewrite length_fmap.
      rewrite /request_operands (proj2 (instruction_inputs api table inputs _ _ stack Hlen)).
      by apply Hgood.
    - intros e after Ha. rewrite request_effect operands_decoded lift_value_exact in Ha.
      destruct Ha as ([x|err] & Hcall & Htag); first done. injection Htag as ->.
      by apply Hbad.
  Qed.
End Typing.
