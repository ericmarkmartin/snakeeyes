From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Methods Interop CallStack CallExecution
  Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameBody FrameStackRuns FrameChecked CapturedFrame.

(* The adapter is an implementation of a known method target. Its
   code can be shared. Its pool records the function and any implicit
   first argument, which may be an instance or a class. *)
Definition method_adapter {Name Id} code (params : list Name) (target : method_target Id) :=
  captured_body code params (method_function target) (method_arguments target []).

Section Execution.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable code : Id.
  Variable params : list Name.
  Variable target : method_target Id.

  Lemma adapter_execution xs w out after :
    NoDup params -> length xs = length params ->
    (frame_execution (method_adapter code params target) api xs w out after <->
     call_object api (method_function target) (method_arguments target xs) w out after).
  Proof.
    intros Hdup Hlen. unfold method_adapter.
    rewrite (captured_execution _ _ _ _ _ _ _ _ _ Hdup Hlen). by destruct target as [f [x|]].
  Qed.

End Execution.

Section Protocol.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable code : Id.
  Variable params : list Name.
  Variable target : method_target Id.
  Variable model : method_model W Id Slot Id.

  Corollary adapter_invokes_target xs w out after :
    NoDup params -> length xs = length params ->
    (frame_execution (method_adapter code params target)
       (replace_calls api (call_function model)) xs w out after <->
     invoke_target model xs target w out after).
  Proof.
    exact (adapter_execution (replace_calls api (call_function model)) code params target
      xs w out after).
  Qed.
End Protocol.

Section Graph.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation m := (stack_semantics (mixed choose (frame_participant api bodies) native)).
  Variable key : Frame.
  Variable code : Id.
  Variable params : list Name.
  Variable target : method_target Id.
  Hypothesis Hbody : bodies key = method_adapter code params target.
  Hypothesis Hnames : NoDup params.

  (* The invocation uses the captured target selected by the registry
     at call time. No repeated lookup on the receiver or class occurs. *)
  Theorem adapter_call wrapper xs w out after :
    choose wrapper xs w = PythonFrame key ->
    length xs = length params ->
    (call m wrapper xs w out after <->
     call m (method_function target) (method_arguments target xs) w out after).
  Proof.
    intros Hselect Hlen.
    rewrite (call_selected m _ _ _ _ Hselect) executed_python Hbody.
    exact (adapter_execution (replace_calls api (call m)) code params target xs w out after Hnames Hlen).
  Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  (* A later class change is harmless if the wrapper still represents
     this target and the code remains live. The frame borrows every
     positional argument and returns each loan on either exit. *)
  Theorem adapter_ready cls wrapper xs w :
    length xs = length params -> heap_closed (heap w) -> live (heap w) code ->
    represents_target (heap w) cls wrapper target ->
    stack_frame_ready (replace_calls api (call m)) bodies m γ heap extra key wrapper xs w.
  Proof.
    intros Hlen Hclosed Hcode Htarget.
    apply checked_on_stack; rewrite Hbody /method_adapter.
    - by apply captured_check.
    - rewrite captured_roots. constructor; first done.
      destruct (represented_live _ _ _ _ Hclosed Htarget) as [Hf Hself].
      constructor; first done. destruct target as [f [x|]]; repeat constructor; done.
  Qed.
End Graph.
