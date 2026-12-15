From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Initialization Examples Named Lowering
  Correspondence ReturnObject ReturnSafety ReturnExamples ReturnUpdate NamedUpdate ListEdits
  ListPop PopRules.

Local Open Scope string_scope.

Definition named_pop count n :=
  let i := pop_index count n in named_update "xs" "picked" i (cut_one i).
Lemma lower_pop count n :
  lower ["xs"] [] (named_pop count n) = Some (pop_at (pop_index count n)).
Proof. by apply lower_named_update. Qed.

Definition pop_heap (items : list nat) : object_heap nat :=
  <[3 := Some (sequence_record receiver_header (Published ListPayload items))]>
    (starting_heap ListPayload).
Definition pop_start items := sequence_start (pop_heap items) 3 receiver_header ListPayload items.
Local Notation active fail := (erase_model 100%Z 5 fail).
Local Notation machine fail := (named_machine (Name := string) (return_model (active fail))).
Local Notation index items n := (pop_index (List.length items) n).
Local Notation entry items n := (NamedFrame [("xs",3)] [] (named_pop (List.length items) n)).
Local Notation contents := (pop_contents 3 receiver_header).

Definition checked_pop fail items n expected remaining :=
  adequate (Λ := machine fail) NotStuck (entry items n) ((pop_start items,None),None)
    (object_exit objects (λ w out, (out = expected ∧ contents w remaining) ∨
        (fail = true ∧ out = Raised 5 ∧ contents w items))).

Lemma derive_pop fail items n expected remaining :
  heap_closed (pop_heap items) ->
  item_result 5 items (index items n) = expected ->
  after_update items (without_item items (index items n)) expected = remaining ->
  checked_pop fail items n expected remaining.
Proof.
  intros Hclosed <- <-. eapply lift_lowered; first apply lower_pop.
  eapply (pop_safety_with 100%Z 5 fail 3 receiver_header items (index items n) return_exampleΣ).
  - exact Hclosed.
  - by rewrite /object_at /pop_heap lookup_insert_eq.
  - rewrite /pop_heap. apply check_live_exact. done.
  - intros w out [[->|[Hfail ->]] Hcontents]; [by left|by right].
Qed.

(* Only one occurrence is removed, even when both entries alias. *)
Example duplicate_kept : checked_pop false [4;4] 0 (Returned 4) [4].
Proof. apply derive_pop; [apply check_closed_exact| |]; done. Qed.

(* The returned item is the modified list itself. *)
Example return_self_unchanged_neighbors :
  checked_pop false [4;3;6] (-2) (Returned 3) [4;6].
Proof. apply derive_pop; [apply check_closed_exact| |]; done. Qed.

Example pop_at_lower_bound :
  checked_pop false [4;6;3] (-3) (Returned 4) [6;3].
Proof. apply derive_pop; [apply check_closed_exact| |]; done. Qed.

Example pop_below_first :
  checked_pop false [4;6;3] (-4) (Raised 5) [4;6;3].
Proof. apply derive_pop; [apply check_closed_exact| |]; done. Qed.

Example pop_empty : checked_pop false [] (-1) (Raised 5) [].
Proof. apply derive_pop; [apply check_closed_exact| |]; done. Qed.

Example pop_or_rollback :
  checked_pop true [4;6;3] (-2) (Returned 6) [4;3].
Proof. apply derive_pop; [apply check_closed_exact| |]; done. Qed.

Section Traces.
  Variable fail : bool.
  Variable items : list nat.
  Variable n : Z.
  Local Notation i := (index items n).
  Local Notation start := (pop_start items).
  Local Notation after := (pop_after 3 start receiver_header items i).
  Implicit Types (out : api_result nat nat).

  Definition pop_trace out count final :=
    language.nsteps (Λ := machine fail) count ([entry items n], ((start,None),None)) []
      ([NamedFinished (result_status out)], ((final,result_channel out),pending_error out)).

  Lemma trace_pop out :
    pop_outcome 5 fail items i out ->
    pop_trace out (pop_cost items i out) (after out).
  Proof.
    intros Hout. eapply lift_lowered_steps; first apply lower_pop.
    apply (realize_pop 100%Z 5 fail 3 start receiver_header items i); last done.
    by rewrite /pop_start /= lookup_singleton_eq.
  Qed.

  (* Adequacy excludes additional results. Conversely, each result
     has a terminating trace with the exact world and step count. *)
  Theorem named_pop_exact out :
    heap_closed (pop_heap items) ->
    (pop_outcome 5 fail items i out <-> ∃ count final, pop_trace out count final).
  Proof.
    intros Hclosed. split.
    - intros Hout. exists (pop_cost items i out), (after out). by apply trace_pop.
    - intros (count & final & Hrun).
      have Hsafe := derive_pop fail items n _ _ Hclosed eq_refl eq_refl.
      have Hr := adequate_result _ _ _ _ Hsafe [] ((final,result_channel out),pending_error out)
        (result_status out) (ltac:(apply language.erased_steps_nsteps; by exists count, [])).
      destruct Hr as (actual & Hdecode & _ & _ & _ & Hres).
      have Hout := proj2 (decode_object_exact (result_channel out) (result_status out) out)
        (conj eq_refl eq_refl).
      change (decode_object (result_channel out) (result_status out) = Some actual) in Hdecode.
      rewrite Hout in Hdecode. injection Hdecode as <-.
      destruct Hres as [[H _]|[Hfail [H _]]]; [by left|by right].
  Qed.
End Traces.

Example pop_success_run :
  pop_trace true [4;6;3] (-2) (Returned 6) 4
    (edit_state (pop_start [4;6;3]) 3 receiver_header [4;3]).
Proof. by apply (trace_pop true [4;6;3] (-2) (Returned 6)); left. Qed.

Example pop_rollback_run :
  pop_trace true [4;6;3] (-2) (Raised 5) 2 (pop_start [4;6;3]).
Proof. by apply (trace_pop true [4;6;3] (-2) (Raised 5)); right. Qed.

Example pop_bad_index_run :
  pop_trace false [4;6;3] (-4) (Raised 5) 1 (pop_start [4;6;3]).
Proof. by apply (trace_pop false [4;6;3] (-4) (Raised 5)); left. Qed.
