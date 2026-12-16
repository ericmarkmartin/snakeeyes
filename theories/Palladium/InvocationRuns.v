From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import StackRuns Invocation.

Section Lift.
  Context {W Id E Frame Native A B C D : Type}.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Variable from_choice to_choice : Id -> list Id -> W -> destination Frame Native.
  Local Notation src := (mixed from_choice python native).
  Local Notation dst := (mixed to_choice python native).
  Hypothesis Hcalls : ∀ f xs w r u,
    call (stack_semantics src) f xs w r u -> call (stack_semantics dst) f xs w r u.

  (* The current participant itself has already been selected. Only
     its nested requests need to respect the changed dispatcher. *)
  Lemma active_frame_refines c σ out after :
    body_run src c σ out after -> body_run dst c σ out after.
  Proof.
    intros Hrun. apply (local_body_sound to_choice python native _ Hcalls).
    eapply body_induction; last exact Hrun.
    intros f xs w r u. by apply completed_fixpoint.
  Qed.

  Lemma suspended_frames_refine ks r w out after :
    finish_stack src ks r w out after -> finish_stack dst ks r w out after.
  Proof.
    induction ks as [|k ks IH] in r, w |- *; first done.
    intros (v & mid & Hbody & Hrest). exists v, mid. split.
    - by apply active_frame_refines.
    - by apply IH.
  Qed.

  Theorem stack_calls_refine q σ out after :
    stack_terminates src q σ out after -> stack_terminates dst q σ out after.
  Proof.
    rewrite !stack_termination. destruct q as [f xs ks|c ks|r ks|r]; last done.
    - destruct σ as [w err]. intros [Hpending (v & mid & Hcall & Hrest)].
      simpl in Hpending. subst err. split; first done.
      exists v, mid. split; [by apply (Hcalls f xs w)|by apply suspended_frames_refine].
    - intros (v & mid & Hbody & Hrest). exists v, mid.
      split; [by apply active_frame_refines|by apply suspended_frames_refine].
    - intros [Hpending Hrest]. split; first done. by apply suspended_frames_refine.
  Qed.
End Lift.

Section Guard.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable test : invocation_guard W Id Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation original := (mixed choose python native).
  Local Notation guarded := (mixed (checked_dispatch choose test) python native).
  Local Notation evidence := (invocation_evidence choose test python native).

  (* This compares every completed execution, including the final
     world and indicator. Time and step counts need not be preserved.
     Progress of the selected implementation is a separate obligation. *)
  Theorem checked_executions q σ out after :
    evidence (call (stack_semantics original)) ->
    evidence (call (stack_semantics guarded)) ->
    stack_terminates guarded q σ out after <-> stack_terminates original q σ out after.
  Proof.
    intros Hold Hnew. split; apply stack_calls_refine.
    - by apply checked_refines.
    - by apply checked_complete.
  Qed.
End Guard.
