From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Binding Sequences Examples Named NamedRuns
  Analysis InferAdequacy MethodEffect MethodChecks DynamicMethods DynamicChecks.

Local Open Scope string_scope.
Local Notation handlers := (table_lookup dynamic_rows).
Local Notation active := (effectful_methods example_model 5 handlers).
Local Notation machine := (named_machine (Name := string) active).
Local Notation start := (initial_state ListPayload).
Local Notation checked := (checked_length 100%Z 5).
Local Notation frame body := (NamedFrame [("x",3)] [] body).
Local Notation steps := (language.nsteps (Λ := machine)).
Local Notation restore w := (install_slot w 3 StoredLength).

Definition dynamic_run n body out after :=
  steps n ([frame body],(start,None)) [] ([NamedFinished out],(after,pending_error out)).

Definition clear_entry := install_slot start 3 (Override 7).
Definition append_entry := install_slot start 3 (Override 8).
Definition cleared := clear_payload clear_entry 3 receiver_header.
Definition appended := append_self append_entry 3 receiver_header receiver_items.
Definition no_method := SequenceState (storage start) ∅.

Lemma dynamic_prefix before after raw next n out final :
  storage before = storage start ->
  size_action active 3 before (Returned raw) after ->
  steps n ([NamedFrame [("alias",3);("x",3)] [("n",length_Z raw)] next],(restore after,None))
    [] ([NamedFinished out],(final,pending_error out)) ->
  dynamic_run (4+n) (through_dynamic next) out final.
Proof.
  intros Hstorage Hstep Hnext. eapply named_prepend; first by eapply NCopyStep with (v := 3).
  eapply named_prepend.
  { by eapply NCallStep with (v := 3) (r := Returned tt) (after := before). }
  eapply named_prepend.
  { eapply NBindLengthStep with (v := 3) (r := Returned raw); [done|exact Hstep]. }
  eapply named_prepend; last exact Hnext.
  by eapply NCallStep with (v := 3) (r := Returned tt) (after := restore after).
Qed.

Lemma clear_action : size_action active 3 clear_entry (checked 0) cleared.
Proof.
  apply (method_dispatch example_model 5 handlers (Override 7) ClearList 0%Z
    3 clear_entry _ _ eq_refl eq_refl).
  exists (Returned tt). split; last done. by exists receiver_header, receiver_items.
Qed.

Lemma append_action : size_action active 3 append_entry (checked 1) appended.
Proof.
  apply (method_dispatch example_model 5 handlers (Override 8) AppendSelf 1%Z
    3 append_entry _ _ eq_refl eq_refl).
  exists (Returned tt). split; last done. by exists receiver_header, receiver_items.
Qed.

Lemma run_dynamic_read before after raw n :
  storage before = storage start ->
  size_action active 3 before (Returned raw) after ->
  slot_result 100%Z 5 StoredLength 3 (restore after) = checked n ->
  effective_slot (restore after) 3 = Some StoredLength ->
  dynamic_run 5 read_dynamic (length_result (checked n)) (restore after).
Proof.
  intros Hstorage Hstep Hlen Hslot.
  eapply (dynamic_prefix _ _ _ _ 1 _ _ Hstorage Hstep).
  eapply named_prepend; last exact (language.nsteps_refl _).
  have -> : pending_error (length_result (checked n)) = Effects.pending (checked n)
    by destruct (checked n).
  eapply NLengthStep with (v := 3); first done. eapply Dispatch with (s := StoredLength).
  - exact Hslot.
  - by split.
Qed.

Example unguarded_exits :
  dynamic_run 5 read_dynamic (Returned 0%Z) (restore cleared) ∧
  dynamic_run 5 read_dynamic (Returned 2%Z) (restore start) ∧
  dynamic_run 5 read_dynamic (Returned 3%Z) (restore appended).
Proof.
  have Hnormal : size_action active 3 start (checked 2) start
    by eapply Dispatch with (s := StoredLength).
  split; last split.
  - exact (run_dynamic_read clear_entry cleared _ 0 eq_refl clear_action eq_refl eq_refl).
  - exact (run_dynamic_read start start _ 2 eq_refl Hnormal eq_refl eq_refl).
  - exact (run_dynamic_read append_entry appended _ 3 eq_refl append_action eq_refl eq_refl).
Qed.

Example guarded_missing :
  dynamic_run 3 guarded_dynamic (Raised 5) no_method.
Proof.
  eapply named_prepend; first by eapply NCopyStep with (v := 3).
  eapply named_prepend.
  { by eapply NCallStep with (v := 3) (r := Returned tt) (after := no_method). }
  eapply named_prepend; last exact (language.nsteps_refl _).
  eapply NBindLengthStep with (v := 3) (r := Raised 5); first done.
  by eapply Missing.
Qed.


Example guarded_returns :
  dynamic_run 6 guarded_dynamic (Returned 2%Z) (restore cleared) ∧
  dynamic_run 6 guarded_dynamic (Returned 3%Z) (restore appended).
Proof.
  split.
  - eapply (dynamic_prefix clear_entry cleared _ _ 2 _ _ eq_refl clear_action).
    eapply named_prepend; first by eapply NIfZeroStep with (z := 0%Z).
    eapply named_prepend; last exact (language.nsteps_refl _). apply NConstantStep.
  - eapply (dynamic_prefix append_entry appended _ _ 2 _ _ eq_refl append_action).
    eapply named_prepend; first by eapply NIfZeroStep with (z := 1%Z).
    eapply named_prepend; last exact (language.nsteps_refl _).
    eapply NLengthStep with (v := 3) (r := checked 3); first done.
    by eapply Dispatch with (s := StoredLength).
Qed.

(* Dropping just the append case would infer an invalid exit report.
   The generic soundness theorem therefore requires coverage of all
   nonprimitive entries. The finite table interface proves it. *)
Theorem incomplete_enumeration :
  let r := Report (Some (singleton_range 2%Z)) true in
  inspect_dynamic TrackUpdates 100%Z ListPayload handlers [Override 7] "x"
    (starting_facts receiver_items) guarded_dynamic = Some r ∧
  ¬ covers_table [Override 7] handlers ∧
  ¬ checked_method_client ListPayload handlers guarded_dynamic (admits 5 r).
Proof.
  cbn zeta. split; first done. split.
  - intros Hbad. specialize (Hbad (Override 8) ltac:(set_solver)). discriminate.
  - intros Hsafe. have Hrun := proj2 guarded_returns.
    have Hexec := proj2 (erased_steps_nsteps _ _) (ex_intro _ 6 (ex_intro _ [] Hrun)).
    destruct (adequate_result _ _ _ _ Hsafe [] _ (Returned 3%Z) Hexec) as [Hbad _].
    by destruct Hbad as [_ Hbad].
Qed.
