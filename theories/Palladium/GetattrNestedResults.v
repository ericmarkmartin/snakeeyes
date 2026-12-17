From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionRuns ExpressionFrame ExpressionExact
  ExpressionContext FrameExact ContextAgreement GetattrGuard GetattrModel GetattrCases
  GetattrNested SavedGlobalModel SavedGlobalProgram.

Import AttrSite AttrCaller AttrNested.

Section Summary.
  Local Notation obj := (tagged_exit ObjectValue).
  Local Notation source valid := (expression_at (api valid) target_table locals).

  (* Substitute just the two sites with successful guard evidence.
     If the first name computation raises, the shortcut must preserve
     that exception. A miss elsewhere retains the original call. *)
  Definition nested_summary (valid : bool) w :=
    match w with
    | EchoInstalled => nested
    | _ => if valid then summary else nested
    end.

  Lemma nested_replacement valid w :
    Site.equivalent (api valid) target_table locals nested (nested_summary valid w) w.
  Proof. destruct valid,w; try by intros. all: apply contextual; done. Qed.

  Lemma nested_summary_at valid w :
    source valid (nested_summary valid w) w (obj (reply valid w)) EchoInstalled.
  Proof.
    destruct w.
    - destruct valid.
      + eapply exact_get with (out := Returned 2).
        * exact (raw_at PickInstalled ltac:(done)).
        * exact (request_at true EchoInstalled).
        * exact (trigger_at EchoInstalled).
      + eapply argument_error; first apply resolve_at.
        apply first_error. exact (request_at false PickInstalled).
    - destruct valid.
      + apply receiver_error. exact (raw_at PickAndRaise ltac:(done)).
      + eapply argument_error; first apply resolve_at.
        apply first_error. exact (request_at false PickAndRaise).
    - eapply exact_call; first apply resolve_at.
      + eapply exact_cons with (x := name valid); first exact (request_at valid EchoInstalled).
        eapply exact_cons with (x := name valid); last apply exact_no_args.
        exact (request_at valid EchoInstalled).
      + by intros.
  Qed.

  (* Replacing both inner sites would pass the receiver as its
     own name to the outer builtin and produce a TypeError. *)
  Example second_cannot_use_first_guard :
    source true nested PickInstalled (Returned (ObjectValue 2)) EchoInstalled ∧
    source true stale PickInstalled (Raised 6) EchoInstalled.
  Proof.
    split.
    - eapply summary_exact; first exact (contextual PickInstalled ltac:(done)).
      exact (nested_summary_at true PickInstalled).
    - eapply exact_call with (out := Raised 6); first apply resolve_at.
      + eapply exact_cons with (x := 2); first exact (raw_at PickInstalled ltac:(done)).
        eapply exact_cons with (x := 2); last apply exact_no_args.
        exact (proj2 rebound).
      + exact (malformed [2;2] EchoInstalled).
  Qed.
End Summary.

(* The outer operation observes the new world even though it
   uses the previously captured object. These conclusions concern
   the unchanged guarded instructions, with all three calls. *)
Theorem nested_getattr_exact valid w out final :
  (∃ n, nsteps (Λ := expression_machine (fast valid) target_table locals.*2)
      n ([Evaluating [] ops],(w,None)) [] ([Complete out],final)) <->
  out = tagged_exit ObjectValue (reply valid w) ∧ final = (EchoInstalled,pending out).
Proof.
  rewrite (summary_execution (api valid) (Getattr.dispatch binding_strings known (api valid))
    (agrees valid) target_table locals _ _ _ _ AttrNested.lowered (nested_replacement valid w)).
  rewrite (exact_return _ _ _ _ _ _ _ _ _ (nested_summary_at valid w)). naive_solver.
Qed.
