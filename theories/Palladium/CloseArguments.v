From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  Block BlockCompiler CloseArgument.

(* Slots are listed in parameter order. Each new initializer
   prepends its result to the locals. Loading the last capture first
   therefore reconstructs the original formal order exactly. *)
Fixpoint close_program slots program :=
  match slots with
  | [] => program
  | i :: rest => close_program rest (SaveCode [LoadConstant i] program)
  end.

Section Close.
  Context `{EqDecision Name} {Id : Type}.
  Local Notation source := (local_block Name Id).

  Fixpoint close_arguments (b : source) (slots : list nat) : option (list Id * source) :=
    match slots with
    | [] => Some ([],b)
    | i :: rest =>
        close_argument b i ≫= λ first,
          (λ pair, (first.1 :: pair.1,pair.2)) <$> close_arguments first.2 rest
    end.

  Lemma close_more b i slots captured closed :
    close_arguments b (i :: slots) = Some (captured,closed) ->
    ∃ x mid xs, closes b i x mid ∧
      close_arguments mid slots = Some (xs,closed) ∧ captured = x :: xs.
  Proof.
    cbn [close_arguments]. intros Hclose.
    apply bind_Some in Hclose as ([x mid] & Hfirst & Hrest).
    apply fmap_Some in Hrest as ([xs z] & Htail & [= -> ->]).
    exists x, mid, xs. split; first by apply close_argument_iff. done.
  Qed.

  Lemma close_tables b slots captured closed :
    close_arguments b slots = Some (captured,closed) ->
    length captured = length slots ∧
    body_pool (returning closed) = body_pool (returning b) ∧
    body_roots (returning closed) = body_roots (returning b).
  Proof.
    induction slots as [|i slots IH] in b,captured |- *; first by intros [= <- <-].
    intros Hclose. apply close_more in Hclose as (x & mid & xs & Hx & Hrest & ->).
    destruct (IH _ _ Hrest) as (Hlen & Hpool & Hroots).
    destruct (close_pool _ _ _ _ Hx) as [Hmid [Hheld _]].
    by rewrite /= Hlen Hpool Hroots.
  Qed.

  Lemma close_values b slots captured closed :
    close_arguments b slots = Some (captured,closed) ->
    Forall2 (λ i v, constants (body_pool (returning b)) !! i = Some v) slots captured.
  Proof.
    induction slots as [|i slots IH] in b,captured |- *; first by intros [= <- <-]; constructor.
    intros Hclose. apply close_more in Hclose as (x & mid & xs & Hx & Hrest & ->).
    destruct (close_pool _ _ _ _ Hx) as (Hmid & _ & Hi).
    constructor; first done. rewrite -Hmid. by apply IH.
  Qed.

  Theorem closed_source {W} (api : expression_runtime W Id) mode b slots captured closed xs w post :
    close_arguments b slots = Some (captured,closed) ->
    (evaluate_block api mode closed xs w post <->
      evaluate_block api mode b (captured ++ xs) w post).
  Proof.
    induction slots as [|i slots IH] in b,captured |- *; first by intros [= <- <-].
    intros Hclose. apply close_more in Hclose as (x & mid & vs & Hx & Hrest & ->).
    by rewrite (IH _ _ Hrest) (close_source _ _ _ _ _ _ _ _ _ Hx).
  Qed.

  Theorem closed_lower b slots captured closed xs :
    close_arguments b slots = Some (captured,closed) ->
    lower_block closed xs = close_program slots <$> lower_block b (captured ++ xs).
  Proof.
    induction slots as [|i slots IH] in b,captured |- *.
    - intros [= <- <-]. cbn [close_program app]. by destruct (lower_block b xs).
    - intros Hclose. apply close_more in Hclose as (x & mid & vs & Hx & Hrest & ->).
      rewrite (IH _ _ Hrest) /lower_block (close_emit _ _ _ _ _ Hx).
      cbn [app length close_program]. by destruct (emit_block b (S (length (vs ++ xs)))).
  Qed.

  Theorem closed_machine {W} (api : expression_runtime W Id) mode b slots captured closed
      xs w post program :
    close_arguments b slots = Some (captured,closed) ->
    lower_block b (captured ++ xs) = Some program ->
    let table := body_pool (returning b) in
    run_segments api table mode (close_program slots program) (body_inputs xs) w post <->
    run_segments api table mode program (body_inputs (captured ++ xs)) w post.
  Proof.
    intros Hclose Hcode table.
    have Hlower := closed_lower _ _ _ _ xs Hclose. rewrite Hcode in Hlower.
    have Hpool := proj1 (proj2 (close_tables _ _ _ _ Hclose)).
    rewrite -(compile_block _ _ _ _ _ _ _ Hcode).
    rewrite -(closed_source _ _ _ _ _ _ _ _ _ Hclose)
      (compile_block _ _ _ _ _ _ _ Hlower). by rewrite Hpool.
  Qed.
End Close.
