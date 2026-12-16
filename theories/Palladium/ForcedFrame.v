From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameSteps ForcedSteps.

Section Frame.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation move := (step_frame api).
  Local Notation frame := (FrameCode table inputs).

  Lemma unique_instruction stack op code w out after :
    at_invocation (Evaluating stack (op :: code)) = false ->
    effect_at (instruction_effect api table inputs op stack) w out after ->
    unique_step move (frame (Evaluating stack (op :: code))) (w,None)
      (Continue (frame (expression_next stack op code out)) (pending out)) after.
  Proof.
    intros Hordinary Hact act next. rewrite ordinary_frame //.
    split.
    - intros (q & err & Hmove & ->).
      apply invoke_step in Hmove as (r & u & Hrun & -> & [= -> ->]).
      by apply Hact in Hrun as [-> ->].
    - intros [-> ->]. do 2 eexists. split; last done. constructor. by apply Hact.
  Qed.

  Lemma unique_request f xs rest code w :
    unique_step move (frame (Evaluating (request_operands f xs rest)
      (InvokeObject (length xs) :: code))) (w,None)
      (Request f xs (FrameSave table inputs rest code)) w.
  Proof.
    intros act after. split; first apply request_unique. intros [-> ->]. constructor.
  Qed.

  Lemma unique_response out w :
    unique_step move (frame (Complete (tagged_exit ObjectValue out))) (w,pending out)
      (Respond out) w.
  Proof.
    intros act after. split; first apply respond_unique. intros [-> ->]. constructor.
  Qed.

  Lemma unique_result v w :
    unique_step move (frame (Evaluating [v] [])) (w,None)
      (Continue (frame (Complete (Returned v))) None) w.
  Proof.
    intros act after. rewrite ordinary_frame //.
    split.
    - intros (q & err & Hstep & ->). by inversion Hstep.
    - intros [-> ->]. do 2 eexists. split; last done. constructor.
  Qed.
End Frame.
