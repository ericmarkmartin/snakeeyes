From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionTransition
  FrameChecked StackWP StackGraph StackProgram CallbackFrames CallbackFrameSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackSafety.

(* The postcondition uses the caller's original public program. Its
   registry and proofs need not mention the inserted Python bodies,
   concrete C entries, pointer layout or private state. *)
Section Adequacy.
  Context {W Frame Aux : Type} `{Countable Id}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable err : Id.
  Variable code : callback -> Id.
  Variable enabled : PythonCallbacks.policy W Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable heap : W -> object_heap Id.
  Local Notation fail := (reject_call (W:=W) err).
  Local Notation base := (abstract_methods choose api bodies fail).
  Local Notation route := (PythonCallbacks.select choose enabled).
  Local Notation frames := (PythonCallbacks.extend bodies code).
  Local Notation p := (generated_methods route api frames fail ptr syms retain).

  Theorem policy_adequate f xs w i σ :
    (∀ g ys v k, choose g ys v = NativeEntry k -> ∃ x, ys = [x]) ->
    (∀ x v, (retain x v).1 = v.1) ->
    (∀ v, live (heap v) err) ->
    (∀ key g ys v, choose g ys v = PythonFrame key ->
      check_frame (bodies key) (length ys) = true ∧
      Forall (live (heap v)) (body_roots (bodies key))) ->
    (∀ tag g x v, choose g [x] v = NativeEntry tag ->
      enabled tag g x v = true -> live (heap v) (code tag)) ->
    heap_closed (heap w) -> Forall (live (heap w)) (f :: xs) -> linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) (((w,i),σ),None)
      (λ r s, s.2 = pending r ∧ preserved σ s.1.2 ∧
        call (stack_semantics p) f xs ((w,i),σ) r s.1 ∧
        stack_graph_exit (stack_semantics base) heap f xs w r (erase s.1)).
  Proof.
    intros Hunary Hkeep Herr Hbody Hcode Hclosed Hargs Hlink.
    destruct (generated_adequate route api frames err ptr syms retain heap
      (callback_arity choose enabled Hunary) Hkeep Herr
      (callback_checks choose bodies code enabled heap Hbody Hcode)
      f xs w i σ Hclosed Hargs Hlink) as [Hrun Hsafe].
    constructor; last done.
    intros rest s r Hsteps.
    destruct (Hrun rest s r Hsteps) as (He & Hp & Hcall & Hpublic & Hg & Hlive).
    split; first done. split; first done. split; first done.
    split; last done. exact (proj1 (PythonCallbacks.equivalent choose api bodies fail
      code enabled f xs w r (erase s.1)) Hpublic).
  Qed.
End Adequacy.
