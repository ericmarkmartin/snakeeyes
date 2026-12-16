From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution
  Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionLower ExpressionFrame
  ExpressionBoundary FrameControl FrameSteps FrameBody FrameResults FrameCheck.

(* Executable and independent of the runtime and the identities of
   the arguments. Use the actual frame layout for all index checks. *)
Definition check_frame `{EqDecision Name} {Id} (body : expression_body Name Id) argc :=
  if decide (NoDup (formals body) ∧ argc = length (formals body)) then
    match lower_return (body_layout body) (body_statement body), body_statement body with
    | Some _, Expr.Return e => call_fragment e
    | None, _ => false
    end
  else false.

Lemma check_frame_iff `{EqDecision Name} {Id} (body : expression_body Name Id) xs :
  check_frame body (length xs) = true <->
    (∃ code, lower_frame body xs = Some code) ∧
    match body_statement body with Expr.Return e => call_fragment e = true end.
Proof.
  rewrite /check_frame /lower_frame. case_decide.
  - destruct (body_statement body) as [e]. destruct (lower_return _ _); naive_solver.
  - naive_solver.
Qed.

Section Checked.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  Theorem check_frame_sound (body : expression_body Name Id) xs w :
    check_frame body (length xs) = true ->
    Forall (live (heap w)) (body_roots body) ->
    source_ready api γ heap extra body xs w.
  Proof.
    intros Hcheck Hlive. apply check_frame_iff in Hcheck as [(code & Hlower) Hfragment].
    split; first by exists code. split; first done.
    destruct (lower_frame_valid _ _ _ Hlower) as (_ & _ & _ & Hlocals & Hcode).
    destruct (body_statement body) as [e].
    have Hargs : ∀ i v, (body_locals body xs).*2 !! i = Some v -> ∃ x, v = ObjectValue x.
    { intros i v. rewrite Hlocals /body_inputs list_lookup_fmap.
      intros (x & _ & ->)%fmap_Some. by exists x. }
    apply (checks_expression api _ _ γ heap (private_roots extra) Hargs e Hfragment code Hcode).
    - intros x after. by exists x.
    - done.
  Qed.

End Checked.

Section Stack.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation m := (stack_semantics (mixed choose (frame_participant api bodies) native)).

  Theorem checked_on_stack key f xs w :
    check_frame (bodies key) (length xs) = true ->
    Forall (live (heap w)) (body_roots (bodies key)) ->
    stack_frame_ready (Σ := Σ) (replace_calls api (call m)) bodies m γ heap extra
      key f xs w.
  Proof.
    intros Hcheck Hlive. apply source_on_stack. by apply check_frame_sound.
  Qed.
End Stack.
