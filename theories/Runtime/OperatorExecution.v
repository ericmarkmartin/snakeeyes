From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase OperatorDispatch.

(* An executable instance for deterministic handlers. The relations
   remain usable when callbacks admit more than one outcome. *)
Definition execution (W A E : Type) := W -> api_result A E * W.
Definition computes {W A E} (step : execution W A E) (action : effect W A E) :=
  forall w out after, action w out after <-> (out,after) = step w.

Section Phase.
  Context {W O S E : Type}.
  Variable call : S -> execution W (option O) E.
  Variable fallback : execution W O E.

  Fixpoint execute_slots (handlers : list S) : execution W O E :=
    λ w, match handlers with
    | [] => fallback w
    | s :: rest => match call s w with
      | (Returned None, mid) => execute_slots rest mid
      | (Returned (Some v), after) => (Returned v, after)
      | (Raised e, after) => (Raised e, after)
      end
    end.

  Lemma execute_slots_exact handlers invoke next :
    (forall s, computes (call s) (invoke s)) -> computes fallback next ->
    computes (execute_slots handlers) (λ w, phase invoke handlers w next).
  Proof.
    intros Hcall Hend. induction handlers as [|s rest IH]; intros w out after.
    - rewrite phase_empty. apply Hend.
    - rewrite phase_step /=. destruct (call s w) as [[[v|]|e] mid] eqn:Hrun.
      + split.
        * intros [(obj & -> & Hobj)|[(err & -> & Herr)|(first & Hnone & _)]].
          -- apply Hcall in Hobj. congruence.
          -- apply Hcall in Herr. congruence.
          -- apply Hcall in Hnone. congruence.
        * intros [= -> ->]. left. exists v. split; first done. by apply Hcall.
      + split.
        * intros [(obj & -> & Hobj)|[(err & -> & Herr)|(first & Hnone & Htail)]].
          -- apply Hcall in Hobj. congruence.
          -- apply Hcall in Herr. congruence.
          -- apply Hcall in Hnone. rewrite Hrun in Hnone. injection Hnone as ->. by apply IH.
        * intros Htail. right. right. exists mid. split; [by apply Hcall|by apply IH].
      + split.
        * intros [(obj & -> & Hobj)|[(err & -> & Herr)|(first & Hnone & _)]].
          -- apply Hcall in Hobj. congruence.
          -- apply Hcall in Herr. congruence.
          -- apply Hcall in Hnone. congruence.
        * intros [= -> ->]. right. left. exists e. split; first done. by apply Hcall.
  Qed.
End Phase.

Section Stage.
  Context {W O S E X T : Type}.
  Variable stage : dispatch_stage W X T S O E.
  Variable call : X -> S -> execution W (option O) E.
  Variable next : T -> X -> execution W O E.

  Definition execute_stage x : execution W O E := λ w,
    execute_slots (call x) (next (select_tag stage x w) x) (choices stage x w) w.

  Lemma execute_stage_exact resume x :
    (forall s, computes (call x s) (invoke_slot stage x s)) ->
    (forall tag, computes (next tag x) (resume tag x)) ->
    computes (execute_stage x) (run_stage stage resume x).
  Proof.
    intros Hcall Hnext w out after. apply execute_slots_exact; [done|apply Hnext].
  Qed.
End Stage.

Section Binary.
  Context {W O S E : Type}.
  Variable model : operator_model W O S E.
  Variable request : binary_request.
  Variable call : O * O -> S -> execution W (option O) E.
  Variable finish : O * O -> execution W O E.

  Definition execute_binary := execute_stage (binary_first model request) call
    (λ _, execute_stage (binary_pair model request) call (λ _, finish)).

  Lemma execute_binary_exact x y :
    (forall s, computes (call (x,y) s) (invoke_binary model request x y s)) ->
    computes (finish (x,y)) (fallback_call model request x y) ->
    computes (execute_binary (x,y)) (binary_call model request x y).
  Proof.
    intros Hcall Hfinish. rewrite -binary_stages_exact.
    apply execute_stage_exact; first done. intros tag.
    apply execute_stage_exact; first done. by intros pair.
  Qed.
End Binary.

Section Power.
  Context {W O S E : Type}.
  Variable model : power_model W O S E.
  Variable how : mode.
  Variable call : O * O * O -> S -> execution W (option O) E.
  Variable reject : O * O * O -> execution W O E.

  Definition execute_power := execute_stage (power_first model how) call (λ _,
    execute_stage (power_pair_stage model) call (λ pair,
      execute_stage (power_last model pair) call (λ _, reject))).

  Lemma execute_power_exact x y z :
    (forall s, computes (call (x,y,z) s) (invoke_power _ _ _ _ model x y z s)) ->
    computes (reject (x,y,z)) (reject_power model x y z) ->
    computes (execute_power (x,y,z)) (power_call model how x y z).
  Proof.
    intros Hcall Hreject. rewrite -power_stages_exact.
    apply execute_stage_exact; first done. intros tag.
    apply execute_stage_exact; first done. intros pair.
    apply execute_stage_exact; first done. by intros slot.
  Qed.
End Power.
