From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame ExpressionEffects
  ExpressionMachine ExpressionCompiler ExpressionRuns ServiceUse ServicePass SegmentEffect
  StatementCheck Statements ExpressionObservations.

(* Summaries constrain successful return identities only. They neither
   promise a return nor forbid mutations or exceptional exits. Lookup
   uses the actual callable and arity, never the spelling of a name. *)
Module Forwarding.
  Inductive rule :=
    | Argument (index : nat)
    | NoSuccess.

  Inductive answer (A : Type) :=
    | Known (v : A)
    | Impossible
    | Unknown.
  Arguments Known {A} _.
  Arguments Impossible {A}.
  Arguments Unknown {A}.

  Definition describes {A} (a : answer A) (v : A) :=
    match a with Known x => v = x | Impossible => False | Unknown => True end.
  Definition optional {A} (v : option A) : answer A :=
    match v with Some x => Known x | None => Unknown end.

  Section Scan.
    Context `{Countable Id}.
    Definition rules := gmap (Id * nat) rule.
    Variable entries : rules.

    Definition runtime_fact {W} (api : expression_runtime W Id) :=
      ∀ f xs w x t, call_object api f xs w (Returned x) t ->
        match entries !! (f,length xs) with
        | Some (Argument i) => xs !! i = Some x
        | Some NoSuccess => False
        | None => True
        end.

    Definition predict_call (args : list (datum Id)) :=
      match args with
      | ObjectValue f :: vs =>
          match as_objects vs with
          | None => Unknown
          | Some xs =>
            match entries !! (f,length xs) with
            | Some (Argument i) => optional (option_map ObjectValue (xs !! i))
            | Some NoSuccess => Impossible
            | None => Unknown
            end
          end
      | _ => Unknown
      end.

    Variable table : pools Id.
    Variable inputs : list (datum Id).

    Definition predict_op op stack :=
      match op with
      | InvokeObject n => predict_call (rev (take (S n) stack))
      | _ => optional (service_output table inputs op)
      end.

    Fixpoint predict code stack :=
      match code with
      | [] => match stack with [v] => Known v | _ => Unknown end
      | op::rest =>
          match predict_op op stack with
          | Known v => predict rest (v :: drop (arity op) stack)
          | Impossible => Impossible
          | Unknown => Unknown
          end
      end.

    Context {W : Type}.
    Variable api : expression_runtime W Id.
    Hypothesis Hvalid : runtime_fact api.

    Lemma call_sound argc args w v t :
      perform api table inputs (InvokeObject argc) args w (Returned v) t ->
      describes (predict_call args) v.
    Proof.
      destruct args as [|[f|z] args]; try done.
      cbn [perform call_effect predict_call]. destruct (as_objects args) as [xs|]; last done.
      intros Hcall. apply lift_value_exact in Hcall as ([x|e] & Hcall & [= ->]).
      specialize (Hvalid _ _ _ _ _ Hcall).
      destruct (entries !! (f,length xs)) as [[i|]|]; try done. by rewrite Hvalid.
    Qed.

    Lemma operation_sound op stack w v t :
      instruction_effect api table inputs op stack w (Returned v) t ->
      describes (predict_op op stack) v.
    Proof.
      intros Hrun. have Hbase := serviced_step table inputs api op stack v w t Hrun.
      have Hbasic : describes (optional (service_output table inputs op)) v.
      { by destruct (service_output table inputs op). }
      destruct op; try exact Hbasic.
      rewrite /instruction_effect in Hrun. case_decide; last done.
      exact (call_sound _ _ _ _ _ Hrun).
    Qed.

    Lemma prediction_sound code stack w v t :
      stack_return api table inputs Possible code stack w
        (λ r u, r = Returned v ∧ u = t) -> describes (predict code stack) v.
    Proof.
      induction code as [|op rest IH] in stack,w |- *.
      - destruct stack as [|x [|y vs]]; try done. by intros [[= ->] _].
      - intros ([x|e] & u & Hrun & Hnext); last by destruct Hnext as [Hbad _].
        have Hx := operation_sound _ _ _ _ _ Hrun. cbn [predict].
        destruct (predict_op op stack) as [y| |]; try done.
        change (x = y) in Hx. subst y. by apply (IH _ u).
    Qed.

    Lemma predicted_exit code w v t :
      segment_effect api table inputs code w (Returned v) t -> describes (predict code []) v.
    Proof.
      intros Hrun. apply (prediction_sound _ _ w _ t), segment_possible.
      by exists (Returned v),t.
    Qed.
  End Scan.

  Section Local.
    Context `{Countable Id, EqDecision Name} {W : Type}.
    Variable api : expression_runtime W Id.
    Variable entries : rules (Id:=Id).
    Variable table : pools Id.
    Hypothesis Hvalid : runtime_fact entries api.

    Lemma predicted_identity (names : list Name) stmt xs code w v t :
      length xs = length names -> object_code table names stmt = Some code ->
      statement_expression api table names stmt xs w (Returned v) t ->
      describes (predict entries table (body_inputs xs) code []) (ObjectValue v).
    Proof.
      intros Hlen Hcode Hrun. apply (predicted_exit _ _ _ _ Hvalid _ w _ t).
      apply (checked_segment _ _ _ _ _ _ Hlen Hcode). by exists (Returned v).
    Qed.
  End Local.
End Forwarding.
