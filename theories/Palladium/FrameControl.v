From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects ExpressionFrame.

(* The Python participant in a shared call stack. Evaluated operands
   belong to the request. The continuation keeps just the untouched
   stack below them, the rest of the code and the frame environment. *)
Record frame_code (Id : Type) := FrameCode {
  frame_pool : pools Id;
  frame_inputs : list (datum Id);
  frame_process : expression_process Id
}.
Record frame_save (Id : Type) := FrameSave {
  saved_pool : pools Id;
  saved_inputs : list (datum Id);
  saved_stack : list (datum Id);
  saved_code : list instruction
}.
Arguments FrameCode {Id} _ _ _.
Arguments FrameSave {Id} _ _ _ _.
Arguments frame_pool {Id} _.
Arguments frame_inputs {Id} _.
Arguments frame_process {Id} _.
Arguments saved_pool {Id} _.
Arguments saved_inputs {Id} _.
Arguments saved_stack {Id} _.
Arguments saved_code {Id} _.

(* The stack protocol needs a total entry function. An unchecked
   failure becomes a stuck frame, so a safety proof must establish
   successful lowering or route the call to a separate fallback. *)
Definition start_frame `{EqDecision Name} {Id} (body : expression_body Name Id) xs :=
  FrameCode (body_pool body) (body_inputs xs)
    (Evaluating [] (default [] (lower_frame body xs))).

Definition resume_frame {Id} (saved : frame_save Id) (out : api_result Id Id) :=
  FrameCode (saved_pool saved) (saved_inputs saved)
    (match out with
     | Returned x => Evaluating (ObjectValue x :: saved_stack saved) (saved_code saved)
     | Raised e => Complete (Raised e)
     end).

Definition at_invocation {Id} (p : expression_process Id) :=
  match p with Evaluating _ (InvokeObject _ :: _) => true | _ => false end.

Definition request_operands {Id} (f : Id) xs stack :=
  rev (ObjectValue <$> (f :: xs)) ++ stack.

Section Steps.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Local Notation signal := (command Id Id (frame_code Id) (frame_save Id)).

  (* In particular the Request rule never consults call_object.
     Another participant will execute the selected implementation. *)
  Inductive step_frame : frame_code Id -> W * option Id -> signal -> W -> Prop :=
  | FrameContinue table inputs p σ q after err :
      at_invocation p = false ->
      expression_step api table inputs p σ q (after,err) ->
      step_frame (FrameCode table inputs p) σ (Continue (FrameCode table inputs q) err) after
  | FrameRequest table inputs f xs stack code w :
      step_frame (FrameCode table inputs
        (Evaluating (request_operands f xs stack) (InvokeObject (length xs) :: code)))
        (w,None) (Request f xs (FrameSave table inputs stack code)) w
  | FrameRespond table inputs out w :
      step_frame (FrameCode table inputs (Complete (tagged_exit ObjectValue out)))
        (w,pending out) (Respond out) w.
End Steps.

Definition frame_participant `{EqDecision Name} {W Id Frame}
    (api : expression_runtime W Id) (bodies : Frame -> expression_body Name Id)
    : participant W Id Id Frame (frame_code Id) (frame_save Id) :=
  Participant (λ key _ xs, start_frame (bodies key) xs) (step_frame api) resume_frame.

Lemma start_lowered `{EqDecision Name} {Id} (body : expression_body Name Id) xs code :
  lower_frame body xs = Some code ->
  start_frame body xs = FrameCode (body_pool body) (body_inputs xs) (Evaluating [] code).
Proof. by intros Hlower; rewrite /start_frame Hlower. Qed.

Lemma rejected_stuck `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    (body : expression_body Name Id) xs σ act after :
  lower_frame body xs = None -> ¬ step_frame api (start_frame body xs) σ act after.
Proof.
  intros Hlower. rewrite /start_frame Hlower /=.
  inversion 1; subst. match goal with H : expression_step _ _ _ _ _ _ _ |- _ => inversion H end.
Qed.

Lemma scalar_stuck {W Id} (api : expression_runtime W Id) table inputs n σ act after :
  ¬ step_frame api (FrameCode table inputs (Complete (Returned (ScalarValue n)))) σ act after.
Proof.
  inversion 1; subst.
  - match goal with H : expression_step _ _ _ _ _ _ _ |- _ => inversion H end.
  - by destruct out.
Qed.
