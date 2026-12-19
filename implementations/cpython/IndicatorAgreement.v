From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackObservation StackGraph
  CallbackFrames NestedCalls NestedGraph NestedFrames.
From SnakeEyes.CAPI Require Import NativeFields.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import NestedAgreement NestedInstance NestedRuns FramedAgreement
  VectorServices MaskService ReplyService PendingFields DispatchInstance DispatchChain DispatchRealization DispatchProfile
  DispatchAgreement ThreadInstance ThreadAgreement IndicatorInstance.

Local Open Scope nat_scope.

Definition indicator_program :=
  profile_program indicator_table indicator_profile.

(* The four checker parameters, thread pointer and Py_TYPE argument
   can coexist. This 48-byte region is reused after each callback. *)
Definition fits_indicator depth (fails : bool) :=
  (8240 + 96 * (if fails then S (S depth) else S depth) ≤ max_alloc_end)%Z.

Lemma fits_any_profile start depth fails :
  fits_indicator depth fails -> fits_profile start depth fails.
Proof.
  have Hspace : helper_space dispatch_sites start ≤ 3.
  { unfold helper_space, mask_space, checker_space. repeat case_match; simpl; lia. }
  unfold fits_indicator, fits_profile, call_space. destruct fails; lia.
Qed.

Lemma indicator_fits depth fails :
  fits_indicator depth fails -> fits_profile indicator_table depth fails.
Proof. apply fits_any_profile. Qed.

Definition reader_result (start : state) (r : api_result nat nat) σ :=
  σ.(st_fntbl) = start.(st_fntbl) ∧
  pending_fields handles dispatch_sites (pending r) σ.(st_heap).

Definition reader_present (start : state) :=
  start.(st_fntbl) !! occurred_at dispatch_sites ≠ None.

Lemma checked_reader start r σ :
  reader_present start ->
  checked_exit handles dispatch_sites start r σ -> reader_result start r σ.
Proof.
  intros Hread [Hft [_ [H|H]]]; last by split.
  by rewrite Hft in H.
Qed.

Definition physical_reply := reader_result indicator_table.

Lemma checked_physical r σ :
  checked_exit handles dispatch_sites indicator_table r σ -> physical_reply r σ.
Proof. by apply checked_reader. Qed.

Section Readers.
  Variable start : state.
  Variable installed : dispatch_profile start.
  Hypothesis Hread : reader_present start.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (profile_program start installed depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),start),None).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Theorem reader_transfer use_python P :
    adequate (Λ:=stack_language (framed_program depth fails use_python)) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s ∧ reader_result start r s.1.2).
  Proof.
    intros Hclient.
    destruct (profile_replacement _ installed depth fails direct log _ _ Hclient)
      as [Hpost Hsafe].
    constructor; last done. intros threads s r Hrun.
    destruct (Hpost _ _ _ Hrun) as [Hp Hobs]. split; first done. split; first done.
    apply checked_reader; first done.
    exact (proj1 (adequate_result _ _ _ _
      (profile_observed _ installed depth fails direct log) _ _ _ Hrun)).
  Qed.
End Readers.

Section Mixed.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (indicator_program depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation initial := (((tt,log),indicator_table),None).
  Local Notation low := (stack_terminates target top initial).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  (* The exception evidence is taken from the final heap of this
     execution, after all checkers, wrappers and relays have returned. *)
  Theorem indicator_replacement use_python P :
    adequate (Λ:=stack_language (framed_program depth fails use_python)) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, P r (tt,s.2) ∧ observe r s ∧ physical_reply r s.1.2).
  Proof. by apply reader_transfer. Qed.

  Theorem python_to_indicator :
    adequate (Λ:=stack_language target) NotStuck top initial
      (λ r s, (r = nested_result fails ∧ s.2 = pending r ∧
          stack_graph_exit (stack_semantics (framed_program depth fails PythonCallbacks.all))
            (nest_heap depth) 13 [10;thunk_id depth] tt r tt) ∧
          observe r s ∧ physical_reply r s.1.2).
  Proof. exact (indicator_replacement _ _ (framed_safe depth fails PythonCallbacks.all)). Qed.

  Theorem indicator_projection r u :
    low r u -> r = nested_result fails ∧ u.1 = (tt,log) ∧
      physical_reply r u.2 ∧ observe r (u,pending r).
  Proof.
    intros Hrun.
    destruct (stack_observe _ _ _ _ _ _ python_to_indicator Hrun)
      as ([Hr _] & Hobs & Hfields).
    destruct (observable _ _ _ _ _ _ _ _ Hobs) as (_ & _ & Hlog). by split_and!.
  Qed.

  Theorem indicator_exits use_python :
    fits_indicator depth fails ->
    ∀ r, stack_terminates (framed_program depth fails use_python) top (tt,None) r tt <->
      ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom. exact (profile_exits _ indicator_profile depth fails direct log use_python
      (indicator_fits _ _ Hroom)).
  Qed.

  Theorem install_indicator :
    fits_indicator depth fails ->
    ∀ r, (∃ τ, stack_terminates (routed_program depth fails direct) top
      (((tt,log),thread_table),None) r ((tt,log),τ)) <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom r.
    have Hfits : fits_linked true true depth fails.
    { unfold fits_indicator in Hroom. unfold fits_linked. lia. }
    exact (iff_trans (iff_sym (thread_exits depth fails direct log PythonCallbacks.all Hfits r))
      (indicator_exits PythonCallbacks.all Hroom r)).
  Qed.
End Mixed.
