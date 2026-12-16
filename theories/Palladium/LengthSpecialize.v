From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral Boxing CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionRuns ExpressionLength.

(* An optimizer may have partial information. The first projection
   names a callable for the actual str identity in the code table.
   The second certifies the behavior of that callable. Neither a
   matching spelling nor a successful lookup alone is sufficient. *)
Record length_snapshot (Id : Type) := LengthSnapshot {
  observed_binding : Id -> option Id;
  implements_length : Id -> bool
}.
Arguments LengthSnapshot {Id} _ _.
Arguments observed_binding {Id} _ _.
Arguments implements_length {Id} _ _.

Definition length_evidence {W Id} (api : expression_runtime W Id)
    (ints : integral_model W Id Id) (known : length_snapshot Id) (w : W) :=
  ∀ name f, observed_binding known name = Some f -> implements_length known f = true ->
    effect_at (resolve_global api name) w (Returned f) w ∧ builtin_length api ints f.

Section Pass.
  Context {Name Id : Type}.
  Variable table : pools Id.
  Variable known : length_snapshot Id.

  (* Only the immediate returned call uses this entry snapshot.
     Descending into later arguments could reuse facts invalidated
     by an earlier callback. Scalar returns are left untouched. *)
  Definition length_candidate (stmt : Expr.statement Name) :=
    match stmt with
    | Expr.Return (Expr.Call (Expr.Global i) [arg]) =>
        match name_at (name_literals table) i with
        | Some (name,_) =>
            match observed_binding known name with
            | Some f => if implements_length known f then Some arg else None
            | None => None
            end
        | None => None
        end
    | _ => None
    end.

  Definition specialize_length stmt :=
    match length_candidate stmt with
    | Some arg => explicit_length arg
    | None => stmt
    end.

  Lemma specialize_raw operand :
    specialize_length (Expr.Return (Expr.RawLength operand)) = Expr.Return (Expr.RawLength operand).
  Proof. reflexivity. Qed.

  Lemma candidate_facts stmt arg :
    length_candidate stmt = Some arg ->
    ∃ i name key f, stmt = global_unary i arg ∧
      name_at (name_literals table) i = Some (name,key) ∧
      observed_binding known name = Some f ∧ implements_length known f = true.
  Proof.
    destruct stmt as [e]. destruct e as [| | | | |callee args| | | ]; try done.
    destruct callee as [| | |i| | | | | ]; try done.
    destruct args as [|x [|y rest]]; try done.
    cbn [length_candidate]. destruct (name_at _ _) as [[name key]|] eqn:Hi; last done.
    destruct (observed_binding _ _) as [f|] eqn:Hf; last done.
    destruct (implements_length _ _) eqn:Himpl; last done.
    intros [= <-]. by exists i, name, key, f.
  Qed.
End Pass.

Section Compiler.
  Context `{EqDecision Name} {W Id : Type}.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable known : length_snapshot Id.
  Variable stmt : Expr.statement Name.
  Local Notation fast := (specialize_length table known stmt).
  Local Notation lower := (lower_return (frame_layout table locals)).

  (* Specialization cannot make an out-of-range literal or an unbound
     operand appear well formed. It preserves lowering success exactly. *)
  Theorem specialization_lowers :
    is_Some (lower stmt) <-> is_Some (lower fast).
  Proof.
    rewrite /specialize_length. destruct (length_candidate _ _ _) as [arg|] eqn:Hsel; last done.
    apply candidate_facts in Hsel as (i & name & key & f & -> & Hi & _).
    have Hbound : Nat.ltb i (length (name_literals table)) = true
      by apply Nat.ltb_lt; eapply lookup_lt_Some; exact Hi.
    cbn [lower_return global_unary explicit_length emit_expression emit_each
      frame_layout name_count]. rewrite Hbound.
    destruct (emit_expression _ arg); simpl; naive_solver.
  Qed.

  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.
  Variable w : W.
  Hypothesis wrap : wrap_integer api = box_integer ints.
  Hypothesis trusted : length_evidence api ints known w.

  Theorem specialization_source mode post :
    (mode = Required -> can_box_lengths api ints) ->
    (evaluate_return api table locals mode stmt w post <->
     evaluate_return api table locals mode fast w post).
  Proof.
    intros Hbox. rewrite /specialize_length.
    destruct (length_candidate _ _ _) as [arg|] eqn:Hsel; last done.
    apply candidate_facts in Hsel as (i & name & key & f & -> & Hi & Hlookup & Himpl).
    destruct (trusted _ _ Hlookup Himpl) as [Hname Hbuiltin].
    by apply (stable_length api ints wrap table locals i name key arg mode w f).
  Qed.

  Variable original optimized : list instruction.
  Hypothesis old_code : lower stmt = Some original.
  Hypothesis new_code : lower fast = Some optimized.
  Local Notation lang := (expression_machine api table locals.*2).

  Theorem specialization_results out final :
    (∃ k, nsteps (Λ:=lang) k ([Evaluating [] original],(w,None)) [] ([Complete out],final)) <->
    (∃ k, nsteps (Λ:=lang) k ([Evaluating [] optimized],(w,None)) [] ([Complete out],final)).
  Proof.
    rewrite -(lower_return_possible _ _ _ _ _ old_code)
      -(lower_return_possible _ _ _ _ _ new_code). by apply specialization_source.
  Qed.

  Theorem specialization_safe post :
    can_box_lengths api ints ->
    (adequate (Λ:=lang) NotStuck (Evaluating [] original) (w,None) post <->
     adequate (Λ:=lang) NotStuck (Evaluating [] optimized) (w,None) post).
  Proof.
    intros Hen. rewrite -(lower_return_safe _ _ _ _ _ old_code)
      -(lower_return_safe _ _ _ _ _ new_code). by apply specialization_source.
  Qed.
End Compiler.
