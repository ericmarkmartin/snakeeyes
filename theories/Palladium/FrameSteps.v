From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameOperands.

Section Inversion.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation move := (step_frame api).
  Local Notation process := (FrameCode table inputs).

  Lemma ordinary_frame stack code σ act after :
    at_invocation (Evaluating stack code) = false ->
    (move (process (Evaluating stack code)) σ act after <->
     ∃ q err, expression_step api table inputs (Evaluating stack code) σ q (after,err) ∧
       act = Continue (process q) err).
  Proof.
    intros Hordinary. split.
    - by inversion 1; subst; [do 2 eexists|discriminate].
    - intros (q & err & Hstep & ->). by constructor.
  Qed.

  Lemma request_frame stack argc code w act after :
    move (process (Evaluating stack (InvokeObject argc :: code))) (w,None) act after <->
    ∃ f xs rest, decode_request argc stack = Some (f,xs,rest) ∧
      act = Request f xs (FrameSave table inputs rest code) ∧ after = w.
  Proof.
    split.
    - inversion 1; subst; first discriminate.
      do 3 eexists. split; [apply operands_decoded|done].
    - intros (f & xs & rest & Hdecoded & -> & ->).
      apply decoded_operands in Hdecoded as [-> ->]. by constructor.
  Qed.

  Lemma request_unique f xs rest code w act after :
    move (process (Evaluating (request_operands f xs rest) (InvokeObject (length xs) :: code)))
      (w,None) act after ->
    act = Request f xs (FrameSave table inputs rest code) ∧ after = w.
  Proof.
    rewrite request_frame operands_decoded.
    by intros (g & ys & stack & [= <- <- <-] & -> & ->).
  Qed.

  Lemma respond_frame r σ act after :
    move (process (Complete r)) σ act after <->
    ∃ out, r = tagged_exit ObjectValue out ∧ σ = (after,pending out) ∧ act = Respond out.
  Proof.
    split.
    - inversion 1; subst.
      + match goal with H : expression_step _ _ _ _ _ _ _ |- _ => inversion H end.
      + by eexists.
    - intros (out & -> & -> & ->). by constructor.
  Qed.

  Lemma respond_unique out w act after :
    move (process (Complete (tagged_exit ObjectValue out))) (w,pending out) act after ->
    act = Respond out ∧ after = w.
  Proof.
    rewrite respond_frame. intros (other & Htag & [= <- _] & ->).
    by destruct out, other; simpl in Htag; naive_solver.
  Qed.
End Inversion.

(* The actual participant does not consult the specified call relation,
   including when the expression machine would be unable to make an
   atomic call. A Request transfers control to the shared dispatcher. *)
Definition replace_calls {W Id} (api : expression_runtime W Id) calls :=
  ExpressionRuntime (resolve_global api) (lookup_field api) calls
    (scalar_bound api) (raw_length api) (wrap_integer api).

Lemma replace_calls_step {W Id} (api : expression_runtime W Id) calls c σ act after :
  step_frame api c σ act after ->
  step_frame (replace_calls api calls) c σ act after.
Proof.
  destruct 1 as [table inputs p σ q after err Hguard Hstep| |]; [|constructor|constructor].
  apply FrameContinue; first done. inversion Hstep; subst; last by constructor.
  apply InvokeStep. destruct op; try done.
Qed.

Theorem frame_independent {W Id} (api : expression_runtime W Id) calls c σ act after :
  step_frame (replace_calls api calls) c σ act after <-> step_frame api c σ act after.
Proof.
  split; last apply replace_calls_step. intros Hstep.
  apply (replace_calls_step _ (call_object api)) in Hstep. by destruct api.
Qed.
