From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing Attributes Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine
  ExpressionFrame ExpressionOwnership ExpressionGraph ExpressionSafety ExpressionLoans
  CallAgreement GetterHeap
  PresenceGraph PresenceLookup PresenceProgram PresenceRoots PresenceResults PresenceTyping.

Import Watched FieldTest WatchCall.
Local Notation inputs which pinned := (body_inputs (args which pinned)).
Local Notation initial_roots which pinned := (input_roots table (inputs which pinned)).

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

Lemma watched_roots which pinned :
  rooted starting (reserve ⊎ list_to_set_disj (initial_roots which pinned)).
Proof.
  have Hl : Forall (live starting) (globals ++ initial_roots which pinned).
  { apply check_roots_exact. by destruct which,pinned. }
  intros x. rewrite /reserve gmultiset_elem_of_disj_union !elem_of_list_to_set_disj -elem_of_app.
  by apply Forall_forall.
Qed.

Definition watch_post which pinned out (s : machine_state world nat) :=
  let roots := result_roots out ++ initial_roots which pinned in
  expression_exit table heap (watch_exit which pinned) (inputs which pinned) out s ∧
  (live (sweep (heap s.1) (list_to_set_disj roots)) 14 <->
    which = ReadAttribute ∨ pinned = true) ∧
  (heap s.1 !! 14 = Some None <-> which = CheckPresence ∧ pinned = false).

(* At frame exit a returned descriptor, an unread argument, or both
   can protect identity 14. An unpinned presence check has already
   retired that identity. Input loans are still with the caller. *)
Theorem watch_safe which pinned :
  adequate (Λ:=expression_machine (fast pinned) table (inputs which pinned)) NotStuck
    (Evaluating [] code) (initial,None) (watch_post which pinned).
Proof.
  have Hinit : adequate (Λ:=expression_machine (fast pinned) table (inputs which pinned))
      NotStuck (Evaluating [] code) (initial,None)
      (expression_exit table heap (watch_exit which pinned) (inputs which pinned)).
  { apply (expression_safe _ _ _ _ resources).
    iMod (tracing_start heap reserve retirement (initial_roots which pinned) initial
      (closed initial) (watched_roots which pinned) with "[]") as (γ) "H".
    { by iIntros (γ) "_". }
    iModIntro. iExists γ, (tracing_policy heap reserve retirement γ). iFrame.
    iPureIntro. apply watch_fast_typed. }
  destruct Hinit as [Hrun Hsafe]. constructor; last done.
  intros rest [w e] out Hsteps.
  have Hpost := Hrun rest (w,e) out Hsteps.
  split; first done.
  destruct Hpost as (_ & [Hout Hw] & Hclosed & Hlive).
  cbn [fst] in Hw,Hclosed,Hlive. subst w out. cbn [fst].
  split.
  2: { clear. destruct which,pinned; vm_compute; intuition discriminate. }
  split.
  - intros (d & Hd). apply sweep_record in Hd as [Hd _].
    have Hstage := proj1 (descriptor_live _) (ex_intro _ d Hd).
    destruct which,pinned; first [by left|by right|by exfalso; apply Hstage].
  - intros H. apply sweep_live; first done.
    + intros x. rewrite elem_of_list_to_set_disj. by apply Forall_forall.
    + constructor. rewrite elem_of_list_to_set_disj.
      change (14 ∈ [answer which;6;function which;2;keep pinned;22;8]).
      destruct which,pinned; rewrite /answer /function /keep; set_solver.
Qed.

(* An optimization that drops the apparently unused formal can
   preserve the result while changing the argument of visit. *)
Example unread_argument_observed :
  ∃ r pinned unpinned,
    frame_execution body (fast true) (args CheckPresence true) initial r pinned ∧
    frame_execution body (fast false) (args CheckPresence false) initial r unpinned ∧
    visited pinned ≠ visited unpinned.
Proof.
  exists (Returned 26), (Snapshot Detached [13]), (Snapshot Released [11]).
  split; first by apply watch_checked. split; [by apply watch_checked|done].
Qed.

(* Erasing the third local from the last-owner check would select
   the release path even when it still aliases the descriptor.
   There is then a completed run, but no root-preserving semantics
   for the frame, even with a completely unconstrained result. *)
Theorem cannot_ignore_alias post :
  ¬ adequate (Λ:=expression_machine (fast false) table (inputs CheckPresence true))
    NotStuck (Evaluating [] code) (initial,None)
    (expression_exit table heap post (inputs CheckPresence true)).
Proof.
  intros Hsafe.
  have Hrun : frame_execution body (fast false) (args CheckPresence true)
      initial (Returned 26) (Snapshot Released [11]).
  { apply (call_frame_iff (api false) _ (both_agree false)).
    by apply (watch_observed CheckPresence false true). }
  have Hl := completed_loans body (fast false) heap _ _ _ _ _ _
    (lowered CheckPresence true) Hsafe Hrun.
  have Hlive : live (heap (Snapshot Released [11])) 14.
  { eapply Forall_forall; first exact Hl. change (14 ∈ [3;2;14;22;8]). set_solver. }
  by apply descriptor_live in Hlive.
Qed.
