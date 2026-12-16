From Stdlib Require Import ssreflect.
From stdpp Require Import list gmap.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionCompiler ExpressionRuns SegmentEffect StatementCheck Statements
  StatementRaise CatchDecision ExpressionObservations Block StoredForward StoredScan StoredEffects StoredSelect.

(* Predict successful exits by following the same postfix order as
   the checked compiler. Values and the summary state are separate.
   In particular, loading a callable does not resolve its behavior. *)
Module Predict.
  Import Forwarding Preview.

  Section Run.
    Context {Id Q : Type}.
    Variable policy : profile Q Id.
    Variable table : pools Id.
    Variable inputs : list (datum Id).

    Fixpoint trace q code stack : answer (datum Id * Q) :=
      match code with
      | [] => match stack with [v] => Known (v,q) | _ => Unknown end
      | op::more =>
          match inspect_op policy table inputs q op (rev (take (arity op) stack)) with
          | Known (v,next) => trace next more (v :: drop (arity op) stack)
          | Unknown => Unknown
          | Impossible => Impossible
          end
      end.

    Context {W : Type}.
    Variable api : expression_runtime W Id.
    Variable rel : Q -> W -> Prop.
    Hypothesis Hservice : services_valid policy api rel.
    Hypothesis Hcall : calls_valid policy api rel.

    Lemma trace_sound code stack q w v t :
      rel q w ->
      stack_return api table inputs Possible code stack w
        (λ r u, r = Returned v ∧ u = t) ->
      predicts rel (trace q code stack) v t.
    Proof.
      induction code as [|op more IH] in stack,q,w |- *; intros Hrel.
      - destruct stack as [|x [|y vs]]; try done. by intros [[= ->] ->].
      - intros ([x|e] & mid & Hrun & Hnext); last by destruct Hnext as [Hbad _].
        rewrite /instruction_effect in Hrun. case_decide; last done.
        have Hx := step_sound policy api rel table inputs q op _ w x mid Hservice Hcall Hrel Hrun.
        cbn [trace]. destruct (inspect_op _ _ _ _ _ _) as [[y next]| |]; try done.
        destruct Hx as [-> Hu]. by apply (IH _ _ mid).
    Qed.

    Theorem trace_exit q code w v t :
      rel q w -> segment_effect api table inputs code w (Returned v) t ->
      predicts rel (trace q code []) v t.
    Proof.
      intros Hrel Hrun. eapply trace_sound; first exact Hrel. apply segment_possible.
      by exists (Returned v),t.
    Qed.
  End Run.

  Section Binding.
    Context `{EqDecision Name, Countable Id} {Q W : Type}.
    Variable policy : profile Q Id.
    Variable api : handler_stack Id -> expression_runtime W Id.
    Variable s : handler_stack Id.
    Variable rel : Q -> W -> Prop.

    Definition probe table : rhs_prediction Q Id :=
      λ q xs ops, trace policy table (body_inputs xs) q ops [].

    Theorem prediction_checked (b : local_block Name Id) :
      services_valid policy (api s) rel -> calls_valid policy (api s) rel ->
      sound_prediction b (probe (body_pool (returning b))) api s rel.
    Proof.
      intros Hservice Hcall names xs rhs ops w v t q Hrel Hlength Hcheck Hrun.
      eapply (trace_exit _ _ _ _ _ Hservice Hcall); first exact Hrel.
      apply (checked_segment _ _ _ _ _ _ Hlength Hcheck). by exists (Returned v).
    Qed.
  End Binding.
End Predict.
