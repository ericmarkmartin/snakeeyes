From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionRuns.

(* A code object and its immutable tables are separate from the
   callable and its evaluated arguments. This first calling convention
   has fixed positional arity. Other cases can be routed elsewhere by
   the runtime, including to an entry that raises an arity error. *)
Record expression_body (Name Id : Type) := Body {
  code_identity : Id;
  formals : list Name;
  body_pool : pools Id;
  body_statement : Expr.statement Name
}.
Arguments Body {Name Id} _ _ _ _.
Arguments code_identity {Name Id} _.
Arguments formals {Name Id} _.
Arguments body_pool {Name Id} _.
Arguments body_statement {Name Id} _.

Definition body_inputs {Id} (xs : list Id) := ObjectValue <$> xs.
Definition body_locals {Name Id} (body : expression_body Name Id) (xs : list Id) :=
  zip (formals body) (body_inputs xs).
Definition body_roots {Name Id} (body : expression_body Name Id) :=
  code_identity body :: pool_roots (body_pool body).

Section Lowering.
  Context `{EqDecision Name} {Id : Type}.
  Variable body : expression_body Name Id.
  Local Notation table := (body_pool body).
  Local Notation locals := (body_locals body).
  Local Notation params := (formals body).

  Definition body_layout :=
    Layout params (length (constants table)) (length (name_literals table)).

  Definition lower_frame (xs : list Id) :=
    if decide (NoDup params ∧ length xs = length params)
    then lower_return body_layout (body_statement body)
    else None.

  Theorem lower_frame_valid xs code :
    lower_frame xs = Some code ->
    NoDup params ∧ length xs = length params ∧
    (locals xs).*1 = params ∧ (locals xs).*2 = body_inputs xs ∧
    lower_return (frame_layout table (locals xs)) (body_statement body) = Some code.
  Proof.
    rewrite /lower_frame. case_decide as H; last done.
    destruct H as [Hunique Hlen]. intros Hcode.
    have Hargs : length (body_inputs xs) = length params by rewrite /body_inputs length_fmap.
    rewrite /frame_layout /body_locals fst_zip ?snd_zip; try lia. by repeat split.
  Qed.

  Lemma lower_frame_arity xs :
    length xs ≠ length params -> lower_frame xs = None.
  Proof. intros Hn. rewrite /lower_frame decide_False; naive_solver. Qed.

  Lemma lower_frame_duplicate xs :
    ¬ NoDup params -> lower_frame xs = None.
  Proof. intros Hdup. rewrite /lower_frame decide_False; naive_solver. Qed.

  (* Bind each argument once in its original position. Distinct names
     are required, but equal values at different positions are fine. *)
  Lemma frame_parameter xs code i name :
    lower_frame xs = Some code -> params !! i = Some name ->
    ∃ x, xs !! i = Some x ∧ locals xs !! i = Some (name,ObjectValue x).
  Proof.
    intros Hlower Hname. destruct (lower_frame_valid _ _ Hlower) as (_ & Hlen & _).
    have Hi : i < length xs by rewrite Hlen; eapply lookup_lt_Some.
    destruct (lookup_lt_is_Some_2 xs i Hi) as [x Hx]. exists x. split; first done.
    by rewrite /body_locals lookup_zip_with /body_inputs list_lookup_fmap Hx Hname.
  Qed.

  Context {W : Type}.
  Variable api : expression_runtime W Id.
  Local Notation lang xs := (expression_machine api table (body_inputs xs)).

  Definition frame_execution (xs : list Id) : effect W Id Id :=
    λ w out after, ∃ code k, lower_frame xs = Some code ∧
      nsteps (Λ := lang xs) k ([Evaluating [] code],(w,None)) []
        ([Complete (tagged_exit ObjectValue out)],(after,pending out)).

  Theorem frame_execution_source xs code w out after :
    lower_frame xs = Some code ->
    (frame_execution xs w out after <->
     evaluate_return api table (locals xs) Possible (body_statement body) w
       (λ r u, r = tagged_exit ObjectValue out ∧ (u,pending r) = (after,pending out))).
  Proof.
    intros Hlower.
    destruct (lower_frame_valid _ _ Hlower) as (_ & _ & _ & Hinputs & Hcode).
    have Hbridge := lower_return_possible api table (locals xs) _ _ Hcode w
      (tagged_exit ObjectValue out) (after,pending out).
    rewrite Hinputs in Hbridge.
    rewrite Hbridge. split.
    - intros (actual & k & Heq & Hrun). replace code with actual by congruence. by exists k.
    - intros (k & Hrun). by exists code, k.
  Qed.
End Lowering.
