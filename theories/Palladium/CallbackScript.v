From Stdlib Require Import ZArith Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding Named NamedRuns.

(* Each call uses the same immutable argument binding. Successful
   calls continue and the first error propagates to the outer caller.
   The final constant represents a unit return. *)
Definition script_exit {Id} (r : api_result unit Id) : outcome Id :=
  match r with Returned _ => Returned 0%Z | Raised e => Raised e end.

Lemma script_exit_injective {Id} (a b : api_result unit Id) :
  script_exit a = script_exit b -> a = b.
Proof. destruct a as [[]|e], b as [[]|d]; simpl; congruence. Qed.

Section Script.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Implicit Types (calls : list F) (x : Id) (w after : W) (r : api_result unit Id).

  Fixpoint script_ready calls x w : Prop :=
    match calls with
    | [] => True
    | f::rest => enabled (invoke_callback m f) x w ∧
        ∀ mid, invoke_callback m f x w (Returned tt) mid -> script_ready rest x mid
    end.

  Inductive script_result : list F -> Id -> W -> api_result unit Id -> W -> Prop :=
    | ScriptDone x w : script_result [] x w (Returned tt) w
    | ScriptNext f rest x w mid r after :
        invoke_callback m f x w (Returned tt) mid ->
        script_result rest x mid r after ->
        script_result (f::rest) x w r after
    | ScriptError f rest x w e after :
        invoke_callback m f x w (Raised e) after ->
        script_result (f::rest) x w (Raised e) after.

  Lemma script_cons f calls x w r after :
    script_result (f::calls) x w r after <->
    (∃ mid, invoke_callback m f x w (Returned tt) mid ∧ script_result calls x mid r after) ∨
    (∃ e, r = Raised e ∧ invoke_callback m f x w (Raised e) after).
  Proof.
    split.
    - intros Hresult. inversion Hresult; subst; [left|right]; eauto.
    - intros [(mid & Hfirst & Hrest)|(e & -> & Herror)].
      + by eapply ScriptNext.
      + by apply ScriptError.
  Qed.

  Lemma script_one f x w r after :
    script_result [f] x w r after <-> invoke_callback m f x w r after.
  Proof.
    rewrite script_cons. split.
    - intros [(mid & Hfirst & Hrest)|(e & -> & Herror)]; last done.
      by inversion Hrest; subst.
    - intros Hstep. destruct r as [[]|e].
      + left. exists after. split; [done|constructor].
      + right. by exists e.
  Qed.

  Lemma ready_has_result calls x w :
    script_ready calls x w -> ∃ r after, script_result calls x w r after.
  Proof.
    induction calls as [|f rest IH] in w |- *.
    - intros _. exists (Returned tt), w. constructor.
    - intros [(r & mid & Hfirst) Hnext]. destruct r as [[]|e].
      + destruct (IH mid (Hnext mid Hfirst)) as (r & after & Hr).
        exists r, after. by eapply ScriptNext.
      + exists (Raised e), mid. by apply ScriptError.
  Qed.

  Context `{EqDecision Name}.
  Variable arg : Name.
  Local Notation machine := (named_machine (Name := Name) m).

  Fixpoint script_body calls : named Name F :=
    match calls with
    | [] => NReturnConstant 0
    | f::rest => NCall f arg (script_body rest)
    end.

  Definition script_start calls x := NamedFrame [(arg,x)] [] (script_body calls).
  Definition script_trace calls x w r after n :=
    language.nsteps (Λ := machine) n ([script_start calls x],(w,None)) []
      ([NamedFinished (script_exit r)],(after,pending_error r)).

  (* The operational callback relation uses the callee's actual
     machine steps and pending indicator. Readiness rules out a
     nondeterministic branch with no possible continuation. *)
  Definition script_action calls x w r after :=
    script_ready calls x w ∧ ∃ n, script_trace calls x w r after n.

  Lemma script_execution calls x w r after :
    script_result calls x w r after ->
    ∃ n, n ≤ S (length calls) ∧ script_trace calls x w r after n.
  Proof.
    intros Hrun. induction Hrun as [x w|f rest x w mid r after Hfirst _ IH|f rest x w e after Herror].
    - exists 1. split; first done. eapply named_prepend; first apply NConstantStep.
      exact (language.nsteps_refl (Λ := machine) _).
    - destruct IH as (n & Hn & Htrace). exists (S n). split; first by simpl; lia.
      eapply named_prepend; last exact Htrace.
      eapply NCallStep with (v := x) (r := Returned tt); [by rewrite /= decide_True|done].
    - exists 1. split; first by simpl; lia.
      eapply named_prepend; last exact (language.nsteps_refl (Λ := machine) _).
      eapply NCallStep with (v := x) (r := Raised e); [by rewrite /= decide_True|done].
  Qed.

  Theorem script_adequate calls x w (φ : outcome Id -> machine_state W Id -> Prop) :
    script_ready calls x w ->
    (∀ r after, script_result calls x w r after -> φ (script_exit r) (after,pending_error r)) ->
    adequate (Λ := machine) NotStuck (script_start calls x) (w,None) φ.
  Proof.
    induction calls as [|f rest IH] in w |- *; intros Hready Hpost.
    - apply frame_adequate.
      + eexists _, _. apply NConstantStep.
      + intros q τ Hstep. inversion Hstep; subst.
        apply final_adequate. by apply (Hpost (Returned tt) w), ScriptDone.
    - destruct Hready as [(r & mid & Hfirst) Hrest]. apply frame_adequate.
      + eexists _, _. eapply NCallStep with (v := x) (r := r);
          [by rewrite /= decide_True|exact Hfirst].
      + intros q τ Hstep. inversion Hstep; subst.
        lazymatch goal with
        | Hfetch : fetch _ _ = Some _, Hact : invoke_callback _ _ _ _ ?res ?z |- _ =>
          rewrite /= decide_True // in Hfetch; injection Hfetch as <-;
          destruct res as [[]|e];
          [apply (IH z (Hrest z Hact)); intros out final Htail;
             apply Hpost; eapply ScriptNext; [exact Hact|exact Htail]
          |apply final_adequate; apply (Hpost (Raised e) z); by apply ScriptError]
        end.
  Qed.

  Theorem script_action_exact calls x w r after :
    script_ready calls x w ->
    (script_action calls x w r after <-> script_result calls x w r after).
  Proof.
    intros Hready. split.
    - intros [_ [n Htrace]].
      have Hsafe := script_adequate calls x w (λ out σ, ∃ y,
        out = script_exit y ∧ σ.2 = pending_error y ∧ script_result calls x w y σ.1)
        Hready (λ y final H, ex_intro _ y (conj eq_refl (conj eq_refl H))).
      have Hrun : rtc (erased_step (Λ := machine))
          ([script_start calls x],(w,None)) ([NamedFinished (script_exit r)],(after,pending_error r)).
      { apply erased_steps_nsteps. by exists n, []. }
      destruct (adequate_result _ _ _ _ Hsafe [] _ (script_exit r) Hrun)
        as (y & Heq & _ & Hy).
      by apply script_exit_injective in Heq as ->.
    - intros Hresult. split; first done.
      destruct (script_execution _ _ _ _ _ Hresult) as (n & _ & Htrace). by exists n.
  Qed.
End Script.
