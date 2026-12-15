From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named Lowering Correspondence
  ReturnObject ReturnSafety ReturnExamples ReturnUpdate ReturnSequences NamedUpdate ListEdits
  ListPop PopRules PopExamples RelativeIndex RelativePop.

Local Open Scope string_scope.
Definition pop_program (n : Z) := named_update "xs" "picked" n n.
Lemma lower_pop_program n : lower ["xs"] [] (pop_program n) = Some (relative_pop n).
Proof. by apply lower_named_update. Qed.

Definition relative_start slot items :=
  sequence_start_with slot (pop_heap items) 3 receiver_header ListPayload items.
Local Notation active fail := (relative_model 100%Z 5 fail).
Local Notation machine fail := (named_machine (Name := string) (return_model (active fail))).
Local Notation index items n := (pop_index (List.length items) n).
Local Notation entry n := (NamedFrame [("xs",3)] [] (pop_program n)).

(* The very same program works for any initial count and slot. Only
   the postcondition refers to the count, never the code. *)
Theorem pop_program_checked slot items n fail :
  heap_closed (pop_heap items) ->
  adequate (Λ := machine fail) NotStuck (entry n) ((relative_start slot items,None),None)
    (object_exit objects (update_exit_with 3 receiver_header items
      (without_item items (index items n)) (pop_outcome 5 fail items (index items n)) slot)).
Proof.
  intros Hclosed. eapply lift_lowered; first apply lower_pop_program.
  eapply (relative_pop_safety 100%Z 5 fail 3 receiver_header items n return_exampleΣ); first done.
  - by rewrite /object_at /pop_heap lookup_insert_eq.
  - by apply check_live_exact.
Qed.

Definition relative_trace slot items n fail out count after :=
  language.nsteps (Λ := machine fail) count ([entry n], ((relative_start slot items,None),None)) []
    ([NamedFinished (result_status out)], ((after,result_channel out),pending_error out)).

Lemma relative_run slot items n fail out :
  pop_outcome 5 fail items (index items n) out ->
  relative_trace slot items n fail out (pop_cost items (index items n) out)
    (pop_after 3 (relative_start slot items) receiver_header items (index items n) out).
Proof.
  intros Hout. eapply lift_lowered_steps; first apply lower_pop_program.
  apply (realize_relative_pop 100%Z 5 fail 3 (relative_start slot items) receiver_header items n);
    last done.
  by rewrite /published_row /relative_start /= lookup_singleton_eq.
Qed.

Local Notation seven := (Override 7).
Local Notation pair := [4;6].
Local Notation before := (relative_start seven pair).

Example reports_seven :
  length_result (inspect_length 100%Z 5 before 3) = Returned 7%Z.
Proof. done. Qed.

(* A raw index computed from that effective method is out of range. *)
Example method_based_position_misses :
  relative_trace seven pair (7-1) false (Raised 5) 1 before.
Proof. by apply (relative_run seven pair (7-1) false (Raised 5)); left. Qed.

Example relative_last :
  relative_trace seven pair (-1) false (Returned 6) 4 (edit_state before 3 receiver_header [4]).
Proof. by apply (relative_run seven pair (-1) false (Returned 6)); left. Qed.

Example same_program_self :
  relative_trace seven [4;6;3] (-1) false (Returned 3) 4
    (edit_state (relative_start seven [4;6;3]) 3 receiver_header pair).
Proof. by apply (relative_run seven [4;6;3] (-1) false (Returned 3)); left. Qed.

Example relative_empty :
  relative_trace seven [] (-1) false (Raised 5) 1 (relative_start seven []).
Proof. by apply (relative_run seven [] (-1) false (Raised 5)); left. Qed.

Example relative_rollback :
  relative_trace seven pair (-1) true (Raised 5) 2 before.
Proof. by apply (relative_run seven pair (-1) true (Raised 5)); right. Qed.
