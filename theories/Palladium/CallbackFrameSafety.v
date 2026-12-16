From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionFrame FrameControl
  FrameChecked StackWP StackGraph StackProgram CallbackFrames.

(* Transfer the static obligations for positional Python frame bodies.
   Only accessible replacement code needs a live identity. The proof
   of [equivalent] is unrestricted by these sufficient safety checks. *)
Section Transfer.
  Context {W Frame : Type} `{Countable Id}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable bodies : Frame -> expression_body string Id.
  Variable code : callback -> Id.
  Variable enabled : PythonCallbacks.policy W Id.
  Variable heap : W -> object_heap Id.
  Local Notation dispatch := (PythonCallbacks.select choose enabled).
  Local Notation frames := (PythonCallbacks.extend bodies code).

  Hypothesis Hunary : ∀ f xs w tag, choose f xs w = NativeEntry tag -> ∃ x, xs = [x].
  Hypothesis Hchecked : ∀ key f xs w, choose f xs w = PythonFrame key ->
    check_frame (bodies key) (length xs) = true ∧
    Forall (live (heap w)) (body_roots (bodies key)).
  Hypothesis Havailable : ∀ tag f x w, choose f [x] w = NativeEntry tag ->
    enabled tag f x w = true -> live (heap w) (code tag).

  Lemma callback_arity f xs w tag :
    dispatch f xs w = NativeEntry tag -> ∃ x, xs = [x].
  Proof. intros Hsel. apply (Hunary f xs w tag). by apply PythonCallbacks.kept_native in Hsel. Qed.

  Lemma callback_checks key f xs w :
    dispatch f xs w = PythonFrame key ->
    check_frame (frames key) (length xs) = true ∧
    Forall (live (heap w)) (body_roots (frames key)).
  Proof.
    destruct key as [key|tag]; intros Hsel.
    - apply PythonCallbacks.existing in Hsel. exact (Hchecked key f xs w Hsel).
    - apply PythonCallbacks.inserted in Hsel as (x & -> & Hroute & Hen).
      split; first by destruct tag.
      have Hlive := Havailable tag f x w Hroute Hen.
      destruct tag; constructor; done.
  Qed.

  Variable api : expression_runtime W Id.
  Variable err : Id.
  Local Notation p := (PythonCallbacks.program choose api bodies (reject_call err) code enabled).
  Local Notation m := (stack_semantics p).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ Id; ghost_varΣ (machine_state W Id)].

  Theorem callback_frames_safe f xs w :
    (∀ v, live (heap v) err) ->
    heap_closed (heap w) ->
    Forall (live (heap w)) (f :: xs) ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m heap f xs w out σ.1).
  Proof.
    intros Herr Hclosed Hargs.
    apply (graph_stack_safe p m heap resources (λ _ _ _, emp%I) f xs w []).
    - exact Hclosed.
    - exact Hargs.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ δ.
      apply (link_graph_stack dispatch api frames err γ heap (λ _ _,emp%I) δ).
      + exact callback_arity.
      + exact Herr.
      + by iIntros (v) "$".
      + intros key g ys v Hsel.
        destruct (callback_checks key g ys v Hsel) as [Hcheck Hlive].
        exact (checked_on_stack api γ heap (λ _ _,emp%I) dispatch frames
          (callbacks (reject_call err)) key g ys v Hcheck Hlive).
  Qed.
End Transfer.
