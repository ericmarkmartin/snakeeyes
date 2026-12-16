From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack Interop
  NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language StackWP StackGraph StackRuns ExpressionTransition
  ReaderManager ReaderRelay ReaderRelaySafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn NativeHistory
  NativeResume NativeCapacity.
From SnakeEyes.Examples.State Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution MixedPrograms
  NestedSafety HandledClient ReaderTable ReadRelay.

Local Open Scope nat_scope.

Section Observations.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable client api : addr.
  Variable choice : reading_case.
  Local Notation verdict := (reading_prediction choice).
  Variable σ : state.
  Local Notation p := (compiled_reading ptr syms client api choice).
  Local Notation m := (stack_semantics p).
  Local Notation start := (Dispatching 69 [68] []).
  Local Notation linked_here := (reader_linked syms client api (tt,σ)).
  Local Notation code := (method_body syms Relay).
  Local Notation changed := (frame_change code NULL_loc (address_of ptr 68) σ).
  Local Notation world := (unit * state)%type.
  Local Notation heap := (λ _ : world,probe_heap).

  Definition reader_observation r (s : world * option nat) :=
    r = reading_answer verdict ∧ s.2 = pending r ∧ changed s.1.2 ∧ preserved σ s.1.2 ∧
    heap_closed probe_heap ∧ Forall (live probe_heap) (exit_identity r :: 69 :: [68]).

  (* Both observations include errors. No space assumption is
     required for the correspondence of an individual transition
     history. The native history records one released outer frame. *)
  Theorem reader_compare r u τ :
    linked_here ->
    stack_terminates p start ((tt,σ),None) r (u,τ) <->
    stack_terminates (reader_public verdict) start (tt,None) r u ∧ changed τ.
  Proof.
    intros [Hrelay Hreader]. rewrite call_termination reader_public_returns
      (reader_execution ptr syms client api choice tt σ r u τ Hrelay
        (handled_registered client api σ Hreader)). tauto.
  Qed.

  Lemma reader_restore τ : changed τ -> preserved σ τ.
  Proof.
    intros (a & b & hs & Hslots & Hfree).
    eapply returned_pair; [|exact Hslots|apply preserved_refl|exact Hfree]. done.
  Qed.

  Theorem reader_realizes r u :
    linked_here -> capacity σ 1 ->
    stack_terminates (reader_public verdict) start (tt,None) r u <->
    ∃ τ, stack_terminates p start ((tt,σ),None) r (u,τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom. split.
    - intros Hrun.
      destruct (reserve_capacity code NULL_loc (address_of ptr 68) σ 0 eq_refl Hroom)
        as (a & b & hs & Hslots & _).
      destruct (resume_pair code _ _ _ _ _ _ _ eq_refl Hslots (preserved_refl _))
        as (τ & Hfree & Hstable).
      exists τ. split; last done. apply (reader_compare _ _ _ Hlink).
      split; first done. by exists a,b,hs.
    - intros (τ & Hrun & _). exact (proj1 (proj1 (reader_compare _ _ _ Hlink) Hrun)).
  Qed.

  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat); handlersΣ nat].
  Local Notation extra :=
    (λ (v : world) (_ : option nat),(⌜reader_linked syms client api v⌝%I : iProp resources)).

  Theorem reader_mixed_safe :
    linked_here ->
    adequate (Λ:=stack_language p) NotStuck start ((tt,σ),None) reader_observation.
  Proof.
    intros Hlink.
    enough (adequate (Λ:=stack_language p) NotStuck start ((tt,σ),None)
      (λ out s, s.2 = pending out ∧ stack_graph_exit m heap 69 [68] (tt,σ) out s.1))
      as Hsafe.
    { destruct Hsafe as [Hdone Hsteps]. constructor; last done.
      intros rest [[u τ] err] r Hrun.
      destruct (Hdone rest _ _ Hrun) as (He & Hr & Hclosed & Hlive).
      destruct Hlink as [Hrelay Hreader].
      apply (reader_execution ptr syms client api choice tt σ r u τ Hrelay
        (handled_registered client api σ Hreader)) in Hr as [-> [_ Hchange]].
      exact (conj eq_refl (conj He (conj Hchange (conj (reader_restore τ Hchange)
        (conj Hclosed Hlive))))). }
    apply (graph_stack_safe p m heap resources (λ _,extra) 69 [68] (tt,σ) []).
    - apply probe_closed.
    - apply check_roots_exact. by vm_compute.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ δ. exact (reader_calls ptr syms client api choice γ δ).
  Qed.
End Observations.

(* The two helpers are generated in different translation units.
   Both their imports and their method bodies coexist in one table. *)
Definition reader_c :=
  {| st_heap := initial_c.(st_heap);
     st_fntbl := <[128%Z := impl_client_get_handled (fn_loc 144%Z)]> initial_c.(st_fntbl) |}.

Lemma reader_table_ready : reader_linked symbols_here 128%Z 144%Z (tt,reader_c).
Proof.
  split; [split; [intros []|split]|split];
    cbn [snd reader_c initial_c st_fntbl symbols_here method_address
      invoke_at increment_at echo_at relay_at]; by simplify_map_eq.
Qed.

Theorem compiled_reading_verified choice :
  let p := compiled_reading handles symbols_here 128%Z 144%Z choice in
  let start := Dispatching 69 [68] [] in
  let initial := ((tt,reader_c),None) in
  (∃ τ, stack_terminates p start initial (reading_answer (reading_prediction choice)) (tt,τ) ∧ preserved reader_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start initial
    (reader_observation handles symbols_here choice reader_c).
Proof.
  split.
  - apply (reader_realizes handles symbols_here 128%Z 144%Z choice reader_c
      _ _ reader_table_ready (empty_capacity 1 ltac:(by vm_compute))).
    exact (proj1 (reader_public_verified (reading_prediction choice))).
  - exact (reader_mixed_safe handles symbols_here 128%Z 144%Z choice reader_c reader_table_ready).
Qed.

Theorem reader_relay_verified verdict :
  let p := reader_mixed handles symbols_here 128%Z 144%Z verdict in
  let start := Dispatching 69 [68] [] in
  let initial := ((tt,reader_c),None) in
  (∃ τ, stack_terminates p start initial (reading_answer verdict) (tt,τ) ∧ preserved reader_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start initial
    (reader_observation handles symbols_here (UseService verdict) reader_c).
Proof. apply (compiled_reading_verified (UseService verdict)). Qed.

Theorem reader_method_verified mode :
  let p := compiled_reading handles symbols_here 128%Z 144%Z (RunMethod mode) in
  let start := Dispatching 69 [68] [] in
  let initial := ((tt,reader_c),None) in
  (∃ τ, stack_terminates p start initial (reading_answer (CheckedManager.projected_verdict mode)) (tt,τ) ∧ preserved reader_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start initial
    (reader_observation handles symbols_here (RunMethod mode) reader_c).
Proof. apply (compiled_reading_verified (RunMethod mode)). Qed.
