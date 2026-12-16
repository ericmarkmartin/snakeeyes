From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import ExpressionFrame StackWP ForcedSteps ForcedStack
  SavedGlobalModel SavedGlobalProgram SavedGlobalSteps BlockCapture BlockCaptureRuns
  BlockCaptureSteps.

Definition capture_cost (refresh : bool) w :=
  match w with
  | PickAndRaise => 16
  | PickInstalled => if refresh then 35 else 37
  | EchoInstalled => if refresh then 35 else 34
  end.

Local Notation trace b := (forced (stack_sequence (capture_program b))).
Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
Local Notation start := (Dispatching 10 outer_args []).
Local Notation suspend k := (suspended_block k).

Lemma capture_mutation refresh w :
  trace refresh (8 + switch_cost w) start (w,None)
    (Returning (switch_answer w) [suspend (switch_slot (selected_target w) refresh)])
    (EchoInstalled,pending (switch_answer w)).
Proof.
  exact (append (capture_suspends refresh [] w) (capture_switched refresh _ w)).
Qed.

(* A single suspension for switch. The next two suspensions are for
   the unary call on y and the four-argument call, in that order. *)
Lemma capture_repeat refresh f :
  trace refresh ((if refresh then 11 else 10) + (2 + 3))
    (Returning (Returned 2) [suspend (switch_slot f refresh)]) (EchoInstalled,None)
    (Dispatching (if refresh then 8 else f) picker_args [suspend (picker_slot f)])
    (EchoInstalled,None).
Proof.
  exact (append (capture_echo_request refresh [] f)
    (append (capture_echo_returns refresh _) (capture_apply refresh [] f _))).
Qed.

Lemma capture_rejected refresh f :
  trace refresh 5 (Dispatching 8 picker_args [suspend (picker_slot f)]) (EchoInstalled,None)
    (CallStack.Finished (Raised 7)) (EchoInstalled,Some 7).
Proof.
  exact (append (capture_arity_error refresh _)
    (append (capture_failed refresh [] (picker_slot f))
      (force_finish (capture_program refresh) EchoInstalled (Raised 7)))).
Qed.

Theorem capture_forced refresh w :
  trace refresh (capture_cost refresh w) start (w,None)
    (CallStack.Finished (capture_answer refresh w)) (EchoInstalled,pending (capture_answer refresh w)).
Proof.
  destruct w.
  - destruct refresh.
    + exact (append (capture_mutation true PickInstalled)
        (append (capture_repeat true 5) (capture_rejected true 5))).
    + exact (append (capture_mutation false PickInstalled)
        (append (capture_repeat false 5)
          (append (capture_picker_returns false _)
            (append (capture_picker_exit false [] 5)
              (force_finish (capture_program false) EchoInstalled (Returned 12)))))).
  - have H := append (capture_mutation refresh PickAndRaise)
      (append (capture_failed refresh [] (switch_slot 5 refresh))
        (force_finish (capture_program refresh) EchoInstalled (Raised 7))).
    by destruct refresh.
  - destruct refresh.
    + exact (append (capture_mutation true EchoInstalled)
        (append (capture_repeat true 8) (capture_rejected true 8))).
    + exact (append (capture_mutation false EchoInstalled)
        (append (capture_repeat false 8) (capture_rejected false 8))).
Qed.

Theorem capture_exact_trace refresh w n out σ :
  nsteps (Λ:=stack_language (capture_program refresh)) n ([start],(w,None)) []
    ([CallStack.Finished out],σ) <->
  n = capture_cost refresh w ∧ out = capture_answer refresh w ∧
    σ = (EchoInstalled,pending (capture_answer refresh w)).
Proof. exact (forced_exact _ _ _ _ _ _ _ _ _ (capture_forced refresh w)). Qed.
