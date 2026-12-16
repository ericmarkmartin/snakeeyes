From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution Expression ExpressionMachine
  ExpressionEffects OperandSort SortOperands.

Definition result_has_sort {Id} s (out : expression_result Id) :=
  match out with Returned v => sort_of v = s | Raised _ => True end.

Section Preservation.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation scope := (runtime_layout table inputs).
  Local Notation action := (instruction_effect api table inputs).
  Local Notation step := (expression_step api table inputs).
  Local Notation side := (expression_sequence api table inputs).

  (* An operation may fail or diverge. Every successful transition
     has the expected representation, regardless of other effects. *)
  Lemma produced_sort op args s w v u :
    produces scope op = Some s ->
    perform api table inputs op args w (Returned v) u ->
    sort_of v = s.
  Proof.
    destruct op as [i|i|i| | |n|z| |]; cbn [produces runtime_layout
      input_sorts constant_slots name_slots]; intros Hs Hrun.
    - destruct args; last done. rewrite list_lookup_fmap in Hs.
      destruct (inputs !! i) as [val|] eqn:Hi; last done.
      cbn [perform] in Hrun. rewrite Hi in Hrun.
      destruct Hrun as [[= ->] _]. by injection Hs.
    - destruct args; last done. destruct (Nat.ltb _ _); last done. injection Hs as <-.
      cbn [perform] in Hrun. destruct (constants table !! i); last done.
      by destruct Hrun as [[= ->] _].
    - destruct args; last done. destruct (Nat.ltb _ _); last done. injection Hs as <-.
      cbn [perform] in Hrun. destruct (name_ids (name_literals table) !! i); last done.
      by destruct Hrun as [[= ->] _].
    - destruct args as [|[x|z] [|y ys]]; try done.
      apply lift_value_exact in Hrun as ([obj|e] & _ & Htag); naive_solver.
    - destruct args as [|[x|a] [|[y|b] [|z zs]]]; try done.
      apply lift_value_exact in Hrun as ([obj|e] & _ & Htag); naive_solver.
    - destruct args as [|[f|z] vs]; try done.
      cbn [perform call_effect] in Hrun. destruct (as_objects vs); last done.
      apply lift_value_exact in Hrun as ([obj|e] & _ & Htag); naive_solver.
    - destruct args; last done. destruct Hrun as [[= ->] _]. by injection Hs.
    - destruct args as [|[x|z] [|y ys]]; try done.
      apply lift_value_exact in Hrun as ([len|e] & _ & Htag); naive_solver.
    - destruct args as [|[x|z] [|y ys]]; try done.
      apply lift_value_exact in Hrun as ([obj|e] & _ & Htag); naive_solver.
  Qed.

  Lemma next_sorts stack op next w v u :
    inspect_op scope op (sort_of <$> stack) = Some next ->
    action op stack w (Returned v) u ->
    sort_of <$> (v :: drop (arity op) stack) = next.
  Proof.
    intros Hchecked Hrun. apply inspected in Hchecked as [_ (s & Hs & ->)].
    unfold instruction_effect in Hrun. case_decide; last done.
    by rewrite fmap_cons fmap_drop (produced_sort _ _ _ _ _ _ Hs Hrun).
  Qed.

  Definition sorted_process s (p : expression_process Id) :=
    match p with
    | Evaluating stack code => inspect_code scope code (sort_of <$> stack) = Some [s]
    | Complete out => result_has_sort s out
    end.

  Lemma sorted_step s p σ q τ :
    sorted_process s p -> step p σ q τ -> sorted_process s q.
  Proof.
    intros Hsort Hstep. destruct Hstep as [stack op code w [v|e] after Hrun|v w].
    - cbn [sorted_process inspect_code] in Hsort.
      destruct (inspect_op _ _ _) as [next|] eqn:Hop; last done.
      cbn [expression_next sorted_process]. by rewrite (next_sorts _ _ _ _ _ _ Hop Hrun).
    - done.
    - by injection Hsort.
  Qed.

  Theorem sorted_prefix s p σ n q τ :
    sorted_process s p ->
    nsteps (Λ:=expression_machine api table inputs) n ([p],σ) [] ([q],τ) ->
    sorted_process s q.
  Proof.
    induction n as [|n IH] in p, σ |- *; intros Hsort Hrun.
    - by inversion Hrun; subst.
    - apply (sequential_more side) in Hrun as (next & υ & Hstep & Hrest).
      eapply IH; [by eapply sorted_step|exact Hrest].
  Qed.
End Preservation.
