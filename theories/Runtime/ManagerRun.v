From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result ContextManager ManagerProfile ManagerScript.

(* Deterministic execution of a script, with an exact correspondence to
   the relational semantics. Setup threads the two wrapper allocations
   through, even if the second lookup or the subsequent call fails. *)
Section Execution.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Local Notation model := (script_model policy script).
  Local Notation result := (api_result Id Id).
  Local Notation pair := (api_result (Id * Id) Id).
  Local Notation outcome := (api_result (completion unit) Id).
  Implicit Types (h after : object_heap Id) (x saved : Id) (reason : api_result unit Id).

  Definition run_lookup which x h : result * object_heap Id :=
    match manager_probe policy h (which,x) with
    | Some (DirectMethod f) => (Returned f,h)
    | Some (BindFunction f self) => (Returned (wrapper_id h),add_wrapper policy h f self)
    | _ => (Raised (missing_error policy which),h)
    end.

  Lemma lookup_exact which x h out after :
    bind_method model which x h out after <-> run_lookup which x h = (out,after).
  Proof.
    rewrite /run_lookup. destruct (manager_probe policy h (which,x)) as [p|] eqn:Hp;
      last by discriminate.
    rewrite (manager_probe_exact policy (script_enter policy script) (script_exit policy script)
      (script_test script) h which x p out after Hp).
    destruct p as [e|f|f self].
    - have -> : e = missing_error policy which.
      { rewrite /manager_probe /= in Hp. destruct (Attributes.class_field _ _ _ _) as [f|];
          last by injection Hp. by destruct (function_slot policy h f). }
      split; [by intros [-> ->]|by intros [= <- <-]].
    - split; [by intros [-> ->]|by intros [= <- <-]].
    - split; [by intros [-> ->]|by intros [= <- <-]].
  Qed.

  Definition run_capture x h : pair * object_heap Id :=
    match run_lookup EnterMethod x h with
    | (Raised e,mid) => (Raised e,mid)
    | (Returned f,first) =>
        match run_lookup ExitMethod x first with
        | (Raised e,mid) => (Raised e,mid)
        | (Returned g,mid) => (Returned (f,g),mid)
        end
    end.

  Lemma capture_exact x h out after :
    capture model x h out after <-> run_capture x h = (out,after).
  Proof.
    split.
    - intros Hstep. rewrite /run_capture.
      destruct Hstep as [e mid final Hen ->|f first e mid cleanup final Hen Hex Hdrop ->|
        f g first mid ready Hen Hex ->]; rewrite (proj1 (lookup_exact _ _ _ _ _) Hen);
        first done; rewrite (proj1 (lookup_exact _ _ _ _ _) Hex); last done.
      by rewrite Hdrop.
    - rewrite /run_capture. destruct (run_lookup EnterMethod x h) as [[f|e] first] eqn:Hen;
        apply lookup_exact in Hen; last first.
      { intros [= <- <-]. by eapply EnterLookupFailed; [exact Hen|]. }
      destruct (run_lookup ExitMethod x first) as [[g|e] mid] eqn:Hex; apply lookup_exact in Hex;
        intros [= <- <-].
      + by eapply Captured; [exact Hen|exact Hex|].
      + eapply ExitLookupFailed with (cleanup := mid); [exact Hen|exact Hex|done|done].
  Qed.

  Definition run_enter x h : pair * object_heap Id :=
    match run_capture x h with
    | (Raised e,mid) => (Raised e,mid)
    | (Returned (f,g),mid) =>
        match enter_event policy script mid f with
        | Raised e => (Raised e,mid)
        | Returned value => (Returned (g,value),mid)
        end
    end.

  Lemma enter_exact x h out after :
    enter_context model x h out after <-> run_enter x h = (out,after).
  Proof.
    split.
    - intros Hstep. rewrite /run_enter.
      destruct Hstep as [e final Hc|f g ready e mid final Hc [Hen ->] ->|
        f g ready value final Hc [Hen ->]]; rewrite (proj1 (capture_exact _ _ _ _) Hc);
        first done; by rewrite -Hen.
    - rewrite /run_enter. destruct (run_capture x h) as [[[f g]|e] mid] eqn:Hc;
        apply capture_exact in Hc; last first.
      { intros [= <- <-]. by apply CaptureFailed. }
      destruct (enter_event policy script mid f) as [value|e] eqn:Hen; intros [= <- <-].
      + eapply Entered; [exact Hc|by split].
      + eapply EnterFailed with (mid := mid); [exact Hc|by split|done].
  Qed.

  Definition run_leave saved reason h : outcome :=
    match exit_event policy script h (saved,exit_args model h reason) with
    | Raised e => Raised e
    | Returned obj =>
        match reason with
        | Raised e => resolve_exception e (truth_reply script e obj)
        | Returned value => Returned (Completed value)
        end
    end.

  Lemma leave_exact saved reason h out after :
    leave_context model saved reason h out after <-> out = run_leave saved reason h ∧ after = h.
  Proof.
    split.
    - intros (reply & mid & [Hex ->] & Hfinish). rewrite /run_leave -Hex.
      destruct reason as [a|e], reply as [obj|err].
      + by destruct Hfinish as (-> & cleanup & -> & ->).
      + exact Hfinish.
      + by destruct Hfinish as (answer & ready & [-> ->] & -> & ->).
      + exact Hfinish.
    - intros [-> ->]. rewrite /run_leave.
      exists (exit_event policy script h (saved,exit_args model h reason)), h. split; first done.
      destruct (exit_event policy script _ _) as [obj|err], reason as [a|e]; try done.
      + split; first done. by exists h.
      + by exists (truth_reply script e obj), h.
  Qed.

  Definition manager_run x h : outcome * object_heap Id :=
    match run_enter x h with
    | (Raised e,mid) => (Raised e,mid)
    | (Returned (saved,value),mid) =>
        let after := edit_exit script mid in
        (run_leave saved (body_reply script value) after,after)
    end.

  Lemma manager_run_exact x h out after :
    with_context model (script_body script) x h out after <-> manager_run x h = (out,after).
  Proof.
    split.
    - intros Hstep. rewrite /manager_run.
      destruct Hstep as [e final Hen|saved value ready reason mid answer final Hen [Hb He] Hl];
        rewrite (proj1 (enter_exact _ _ _ _) Hen); first done.
      apply leave_exact in Hl. destruct Hl as [-> ->]. by rewrite Hb He.
    - rewrite /manager_run. destruct (run_enter x h) as [[[saved value]|e] mid] eqn:Hen;
        apply enter_exact in Hen; intros [= <- <-].
      + eapply RunBody with (mid := edit_exit script mid) (reason := body_reply script value);
          [exact Hen|done|by apply leave_exact].
      + by apply SetupFailed.
  Qed.
End Execution.
