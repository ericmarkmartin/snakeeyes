From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower
  ExpressionFrame OperandSort SortCheck Block BlockCheck WithSource.

Record with_code := WithCode {
  acquire_code : list instruction;
  suite_code : list instruction
}.

Section Check.
  Context `{EqDecision Name} {Id : Type}.
  Variable source : with_return Name Id.
  Local Notation body := (suite source).
  Local Notation table := (body_pool body).
  Local Notation operand := (manager_operand source).
  Local Notation name := (as_name source).

  (* Reuse local-block lowering to resolve names and place the new
     slot at offset zero. At execution time entry fills that slot. *)
  Definition with_layout := Block [(name,operand)] body.

  Definition emit_with argc :=
    match emit_block with_layout argc with
    | Some (SaveCode first (ReturnCode last)) => Some (WithCode first last)
    | _ => None
    end.

  Definition analyze_with argc :=
    let scope := SortLayout (replicate argc RefSort)
      (length (constants table)) (length (name_literals table)) in
    emit_with argc ≫= λ p,
      match check_result scope (acquire_code p) with
      | Some RefSort => (λ s, (s,p)) <$> check_result (save_sort scope RefSort) (suite_code p)
      | _ => None
      end.

  Definition object_with argc :=
    match analyze_with argc with Some (RefSort,p) => Some p | _ => None end.

  Theorem emit_with_valid xs p :
    emit_with (length xs) = Some p <->
    NoDup (formals body) ∧ length xs = length (formals body) ∧
    (body_locals body xs).*2 = body_inputs xs ∧
    lower_return (frame_layout table (body_locals body xs)) (Expr.Return operand) =
      Some (acquire_code p) ∧
    lower_return (extend_layout (frame_layout table (body_locals body xs)) name)
      (body_statement body) = Some (suite_code p).
  Proof.
    destruct p as [first last].
    have He : emit_with (length xs) = Some (WithCode first last) <->
        lower_block with_layout xs = Some (SaveCode first (ReturnCode last)).
    { unfold lower_block,emit_with. destruct (emit_block _ _) as [[|? [|]]|]; naive_solver. }
    rewrite He lower_block_iff.
    cbn [with_layout initializers returning emit_bindings acquire_code suite_code lower_return].
    rewrite bind_Some. split.
    - intros (H1 & H2 & H3 & pre & Hpre & Htail).
      apply fmap_Some in Htail as (rest & Hrest & [= Hfirst Hlast]). subst pre rest.
      apply fmap_Some in Hrest as (code & Hcode & [= ->]). done.
    - intros (H1 & H2 & H3 & Hpre & Htail). repeat (split; first done). exists first. by rewrite Htail.
  Qed.

  Theorem analyze_with_iff (xs : list Id) s p :
    analyze_with (length xs) = Some (s,p) <->
      emit_with (length xs) = Some p ∧
      check_result (runtime_layout table (body_inputs xs)) (acquire_code p) = Some RefSort ∧
      check_result (save_sort (runtime_layout table (body_inputs xs)) RefSort)
        (suite_code p) = Some s.
  Proof.
    rewrite /analyze_with /runtime_layout body_input_sorts bind_Some. split.
    - intros (q & Hcode & Hsort).
      destruct (check_result _ (acquire_code q)) as [[|]|] eqn:Hacq; try done.
      apply fmap_Some in Hsort as (k & Hk & [= <- <-]). done.
    - intros (Hcode & Hacq & Hs). exists p. by rewrite Hacq Hs.
  Qed.

  Corollary object_with_iff (xs : list Id) p :
    object_with (length xs) = Some p <->
      emit_with (length xs) = Some p ∧
      check_result (runtime_layout table (body_inputs xs)) (acquire_code p) = Some RefSort ∧
      check_result (save_sort (runtime_layout table (body_inputs xs)) RefSort)
        (suite_code p) = Some RefSort.
  Proof.
    rewrite -analyze_with_iff /object_with.
    destruct (analyze_with _) as [[[|] code]|]; naive_solver.
  Qed.
End Check.
