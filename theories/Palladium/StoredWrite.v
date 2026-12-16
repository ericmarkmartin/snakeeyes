From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionCalls Block Flow
  StatementSlots StatementAssign Statements StatementRaise NestedCatch NestedCatchRuns
  CatchHeap CatchProgram CatchCalls NestedCatchProgram AssignProgram AssignTrace
  StoredLocals StoredBlock StoredRelease StoredExecution.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The lexical block corresponds to the inner try of write_local.
   It keeps a new slot for current and another for ignored. *)
Definition write_block := Block
  [("saved",call_guard "echo" "err");
   ("current",call_guard "transform" "saved");
   ("ignored",call_guard "use" "current")]
  (Body write_identity write_caught_names catch_table (return_call "echo" "current")).
Definition write_hints := ["ignored";"current"].
Definition saved_inputs c := 13::write_args c.
Definition saved_reply c := (13::written c,write_attempt c).
Definition write_routes :=
  BindRoute (local_call 6 0) (BindRoute (local_call 5 0)
    (BindRoute (local_call 7 0) (ExitRoute (local_call 9 1)))).

Lemma lexical_checked c :
  lower_routine (Flow.from_block write_block) (saved_inputs c) = Some write_routes.
Proof. done. Qed.

(* The hint for current cannot suppress the overwrite of a formal. *)
Lemma compact_source : store_block write_hints write_block = save_current.
Proof. done. Qed.

Lemma compact_checked :
  lower_suite catch_table write_caught_names 8 (store_block write_hints write_block) = Some write_try.
Proof. done. Qed.

(* Omitting saved would leave a read in an argument of transform. *)
Example used_omission_rejected :
  lower_suite catch_table write_caught_names 8
    (store_block ("saved"::write_hints) write_block) = None.
Proof. done. Qed.

Example scalar_omission_rejected :
  lower_suite catch_table write_caught_names 8
    (store_bindings write_hints write_caught_names [("ignored",Expr.Scalar 2)]
      (return_call "echo" "current")) = None.
Proof. done. Qed.

Definition guards_write := block_pins effective checked_context inactive_unavailable
  catch_model caught write_block write_hints.
Definition caller_pins c := if initially_same c then [13] else [13;6].

Lemma returned_borrow s f x v :
  Returned v = call_answer s f x -> v = x.
Proof.
  unfold call_answer. case_bool_decide; first by intros [=].
  by destruct (visible_handler s).
Qed.

Lemma no_drops pins : covered_by (Id:=nat) pins [].
Proof. intros x. by rewrite elem_of_nil. Qed.

Lemma guarded_single pins x : x ∈ pins -> covered_by (Id:=nat) pins [x].
Proof. intros H y. rewrite elem_of_cons elem_of_nil. naive_solver. Qed.

Theorem write_guarded c :
  guards_write (caller_pins c) (saved_inputs c) unlinked.
Proof.
  have He : 13 ∈ caller_pins c by unfold caller_pins; destruct (initially_same c); left.
  have Ho : initial_current c ∈ caller_pins c.
  { unfold caller_pins, initial_current. destruct (initially_same c); [by left|by right; left]. }
  have Hsave := guard_call_for write_caught_names caught (saved_inputs c)
    "echo" "err" 8 13 unlinked eq_refl eq_refl.
  intros v mid Hv. apply Hsave in Hv as [Hv ->].
  apply returned_borrow in Hv. subst v.
  split; first by apply no_drops. split.
  - have Hwrite := guard_call_for prepared_names caught (13::saved_inputs c)
      "transform" "saved" (transform_id c) 13 unlinked eq_refl eq_refl.
    intros y t Hy. apply Hwrite in Hy as [Hy ->].
    apply returned_borrow in Hy. subst y.
    split; first by apply guarded_single. split; last by intros; apply no_drops.
    intros z u Hz.
    have Huse := guard_call_for prepared_names caught (13::13::write_slots c 13)
      "use" "current" (use_object c) 13 (call_after caught (transform_id c) unlinked)
      eq_refl eq_refl.
    apply Huse in Hz as [Hz _]. apply returned_borrow in Hz. subst z.
    split; first by apply guarded_single. split; first done. intros. apply no_drops.
  - intros out t Hstep. apply (replace_result c) in Hstep as [-> _].
    by apply guarded_single.
Qed.

(* Counterexample to an unconditional replacement. A last-owner
   cleanup for 6 installs the context link for exception 17. Even
   though use and echo succeed, the changed world is observable. *)
Definition cleanup_case := WriteCase NoFailure false false.
Definition record_drop : release_action link_world nat :=
  λ dropped _ w t, t = if bool_decide (6 ∈ dropped) then layered_after else w.

Lemma drop_respects_13 : silent_for [13] record_drop.
Proof.
  intros dropped e w Hcover u. unfold record_drop. case_bool_decide as Hd; last done.
  specialize (Hcover _ Hd). by rewrite elem_of_cons elem_of_nil in Hcover; naive_solver.
Qed.

Definition writes_with_drops c release :=
  block_releases effective caught write_block write_hints release (saved_inputs c) unlinked.

Theorem cleanup_observed :
  writes_with_drops cleanup_case record_drop (saved_reply cleanup_case) layered_after ∧
  ¬ suite_effect effective checked_context catch_table inactive_unavailable catch_model
    caught write_caught_names save_current (saved_inputs cleanup_case)
      unlinked (saved_reply cleanup_case) layered_after.
Proof.
  split; last by intros H; apply (save_result cleanup_case) in H as [_ H].
  have Hsave := guard_call_for write_caught_names caught (saved_inputs cleanup_case)
    "echo" "err" 8 13 unlinked eq_refl eq_refl.
  have Hwrite := guard_call_for prepared_names caught (13::saved_inputs cleanup_case)
    "transform" "saved" 8 13 unlinked eq_refl eq_refl.
  have Huse := guard_call_for prepared_names caught (13::13::written cleanup_case)
    "use" "current" 8 13 layered_after eq_refl eq_refl.
  have Hend := handler_call_for prepared_names caught (13::13::written cleanup_case)
    "echo" "current" 8 13 layered_after eq_refl eq_refl.
  exists (Returned 13),unlinked. split; first by apply Hsave.
  exists unlinked,(13::13::written cleanup_case,Returned 13),layered_after.
  split; first done. split; last done.
  exists (Returned 13),unlinked. split; first by apply Hwrite.
  exists layered_after,(13::13::written cleanup_case,Returned 13),layered_after.
  split; first done. split; last done.
  exists (Returned 13),layered_after. split; first by apply Huse.
  exists layered_after,(13::13::written cleanup_case,Returned 13),layered_after.
  split; first done. split; last done. by apply Hend.
Qed.

Theorem insufficient_pins :
  ¬ guards_write [13] (saved_inputs cleanup_case) unlinked.
Proof.
  intros Hcover. destruct cleanup_observed as [Hrun Hbad]. apply Hbad.
  exact (proj1 (release_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ drop_respects_13 Hcover _ _) Hrun).
Qed.

(* The same modeled cleanup remains available when 6 is not pinned.
   Its observable action is suppressed by an independent owner of 6. *)
Definition pinned_release (pins : list nat) : release_action link_world nat :=
  λ dropped e w t, if bool_decide (6 ∈ pins) then t = w else record_drop dropped e w t.

Lemma pinned_quiet pins : silent_for pins (pinned_release pins).
Proof.
  intros dropped e w Hcover u. unfold pinned_release, record_drop.
  case_bool_decide; first done. case_bool_decide as Hd; last done.
  by specialize (Hcover _ Hd).
Qed.
