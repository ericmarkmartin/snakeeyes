From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  FrameControl FrameSteps FrameBody ExpressionProduct FrameProjection FrameReadiness.

Section Product.
  Context {W Id S : Type}.
  Variable api : expression_runtime W Id.
  Variable public : positional W Id Id.
  Variable calls : positional (W*S) Id Id.
  Local Notation high := (replace_calls api public).
  Local Notation low := (replace_calls (extend_expression S api) calls).

  Lemma ordinary_product table inputs op stack :
    ordinary op ->
    extends_effect (instruction_effect high table inputs op stack)
      (instruction_effect low table inputs op stack).
  Proof.
    intros Hop.
    have Heq : instruction_effect high table inputs op stack =
        instruction_effect api table inputs op stack by destruct op.
    rewrite Heq. apply extend_instruction. by destruct op.
  Qed.

  Lemma projection_product (valid : W * S -> Prop) :
    (∀ v t, v.2 = t.2 -> valid v -> valid t) ->
    projects_calls fst valid public calls ->
    frame_projection fst valid (λ v t, v.2 = t.2) high low.
  Proof.
    intros Hvalid Hcalls. constructor; last done.
    intros table inputs op stack Hop [w s] Hv.
    have Hstep := ordinary_product table inputs op stack Hop.
    split.
    - intros (out & u & Ha). exists out, (u,s). by apply Hstep.
    - intros out [u t] Hr. apply Hstep in Hr as [Ha ->]. split; first done.
      split; last done. by apply (Hvalid (w,s)).
  Qed.
End Product.

Section Double.
  Context {W Id Aux S : Type}.
  Local Notation world := ((W * Aux) * S)%type.
  Variable api : expression_runtime W Id.
  Variable public : positional W Id Id.
  Variable calls : positional world Id Id.
  Local Notation high := (replace_calls api public).
  Local Notation middle := (extend_expression Aux api).
  Local Notation low := (replace_calls (extend_expression S middle) calls).
  Local Notation view := (λ v : world, v.1.1).

  Lemma projection_double (valid : world -> Prop) :
    (∀ v t, v.1.2 = t.1.2 -> v.2 = t.2 -> valid v -> valid t) ->
    projects_calls view valid public calls ->
    frame_projection view valid (λ v t, v.1.2 = t.1.2 ∧ v.2 = t.2) high low.
  Proof.
    intros Hvalid Hcalls. constructor; last done.
    intros table inputs op stack Hop [[w i] s] Hv.
    have Hi := ordinary_product api public (call_object middle) table inputs op stack Hop.
    have Hs := ordinary_product middle (call_object middle) calls table inputs op stack Hop.
    split.
    - intros (out & u & Ha). exists out, ((u,i),s).
      apply Hs. split; last done. by apply Hi.
    - intros out [[u j] t] Hr. apply Hs in Hr as [Hr ->].
      apply Hi in Hr as [Ha ->]. split; first done. split; last done.
      by apply (Hvalid ((w,i),s)).
  Qed.
End Double.

Section Services.
  Context `{EqDecision Name} {W Frame Other Native C K S : Type}
    `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable high : call_semantics W Id Id Frame Other.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation original := (replace_calls api (call high)).
  Local Notation source := (stack_frame_ready original bodies high γ heap extra).

  Section Single.
    Variable choose : Id -> list Id -> W * S -> destination Frame Native.
    Variable native : participant (W*S) Id Id (option Native) C K.
    Variable valid : W * S -> Prop.
    Variable private : S -> iProp Σ.
    Local Notation base := (extend_expression S api).
    Local Notation low := (stack_semantics (mixed choose (frame_participant base bodies) native)).
    Local Notation actual := (replace_calls base (call low)).

    (* The binding can own physical memory or a linear ghost token.
       Non-call instructions leave it alone. The contract used for
       nested requests is responsible for re-establishing it. *)
    Theorem stack_frame_product key f xs v :
      (∀ v t, v.2 = t.2 -> valid v -> valid t) ->
      projects_calls fst valid (call high) (call low) ->
      valid v -> source key f xs v.1 ->
      stack_frame_ready actual bodies low γ (λ z, heap z.1)
        (λ z e, (extra z.1 e ∗ private z.2)%I) key f xs v.
    Proof.
      intros Hvalid Hcalls.
      refine (extend_stack_frame fst valid _ original base bodies choose native γ heap extra
        (λ v _, private v.2) (projection_product _ _ _ _ Hvalid Hcalls) _ high key f xs v).
      intros a b e _ _ Hab. rewrite Hab. by iIntros "$".
    Qed.
  End Single.
End Services.

Section Methods.
  Context `{EqDecision Name} {W Frame Other Native C K Aux S : Type}
    `{Countable Id, !objectsG Σ Id}.
  Local Notation world := ((W * Aux) * S)%type.
  Local Notation view := (λ v : world, v.1.1).
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable high : call_semantics W Id Id Frame Other.
  Variable choose : Id -> list Id -> world -> destination Frame Native.
  Variable native : participant world Id Id (option Native) C K.
  Variable valid : world -> Prop.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation original := (replace_calls api (call high)).
  Local Notation base := (extend_expression S (extend_expression Aux api)).
  Local Notation low := (stack_semantics (mixed choose (frame_participant base bodies) native)).
  Local Notation actual := (replace_calls base (call low)).

  Theorem stack_frame_double key f xs v :
    (∀ v t, v.1.2 = t.1.2 -> v.2 = t.2 -> valid v -> valid t) ->
    projects_calls view valid (call high) (call low) ->
    valid v -> stack_frame_ready original bodies high γ heap extra key f xs v.1.1 ->
    stack_frame_ready actual bodies low γ (λ z, heap z.1.1)
      (λ z e, (extra z.1.1 e ∗ ⌜valid z⌝)%I) key f xs v.
  Proof.
    intros Hvalid Hcalls.
    refine (extend_stack_frame view valid _ original base bodies choose native γ heap extra
      (λ v _, ⌜valid v⌝%I) (projection_double _ _ _ _ Hvalid Hcalls) _ high key f xs v).
    by intros a b e _ Hb _; iIntros "_"; iModIntro.
  Qed.
End Methods.
