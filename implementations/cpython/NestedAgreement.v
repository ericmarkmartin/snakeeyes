From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackObservation NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge.
From SnakeEyes.CPython Require Import ReferenceCounts NestedBinding NestedCountSafety
  NestedErrorSafety NoArgsSteps.

Local Open Scope nat_scope.

(* Hide the extension's private log and the entire Caesium state.
   The abstract program knows only its Python result and world. *)
Definition source_run depth fails out :=
  stack_terminates (nested_program depth fails)
    (Dispatching 13 [10;thunk_id depth] []) (tt,None) out tt.

Lemma source_exact depth fails r : source_run depth fails r <-> r = nested_result fails.
Proof. unfold source_run. rewrite call_termination. apply nested_exact. Qed.

Section Agreement.
  Variable site : option noargs_sites.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Variable log : list nat.
  Local Notation p := (chain_program depth fails ptr syms site).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),start),None).
  Local Notation low := (stack_terminates p top initial).
  Local Notation high := (source_run depth fails).

  Definition observation :=
    if fails then error_observation depth ptr n tail log
    else nested_observation depth ptr n tail log.

  Definition chain_safe := adequate (Λ:=stack_language p) NotStuck top initial observation.

  Theorem safety : counted_link_at site ptr syms start n tail -> count_matches 1 n -> chain_safe.
  Proof.
    intros Hlink Hn. unfold chain_safe, observation. destruct fails.
    - by apply counted_chain_error.
    - by apply counted_chain_safe.
  Qed.

  Lemma observable r s :
    observation r s -> high r ∧ s.2 = pending r ∧ s.1.1 = (tt,log).
  Proof.
    unfold observation. rewrite source_exact.
    destruct fails; intros (-> & -> & Hlog & _); by split_and!.
  Qed.

  (* Transport a verified client postcondition without introducing
     the private C state or physical representation into its proof. *)
  Theorem transfer P :
    adequate (Λ:=stack_language (nested_program depth fails)) NotStuck top (tt,None) P ->
    chain_safe ->
    adequate (Λ:=stack_language p) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observation r s).
  Proof.
    intros Hclient [Hpost Hsafe]. constructor; last done.
    intros threads s r Hrun. have Hobs := Hpost threads s r Hrun.
    split; last done. destruct (observable _ _ Hobs) as (Hsource & He & _).
    rewrite He. exact (stack_observe _ _ _ _ _ _ Hclient Hsource).
  Qed.

  Theorem projection r u :
    chain_safe -> low r u -> high r ∧ u.1 = (tt,log) ∧ observation r (u,pending r).
  Proof.
    intros Hsafe Hlow. have Hobs := stack_observe _ _ _ _ _ _ Hsafe Hlow.
    destruct (observable _ _ Hobs) as (Hsource & _ & Hlog). by split_and!.
  Qed.

  (* Abstract and concrete executions agree on all Python return
     values, including exception identities. Supply one actual run
     to exclude a binding that can only loop on stack allocation. *)
  Theorem agreement (h : heap_state) :
    chain_safe ->
    (∃ τ, low (nested_result fails) ((tt,log),τ) ∧ τ.(st_heap) = h) ->
    ∀ r, high r <-> ∃ τ, low r ((tt,log),τ) ∧ τ.(st_heap) = h.
  Proof.
    intros Hsafe Hrun r. split.
    - intros Hr. by apply source_exact in Hr as ->.
    - intros (τ & Hlow & _). exact (proj1 (projection _ _ Hsafe Hlow)).
  Qed.
End Agreement.
