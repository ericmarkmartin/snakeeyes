From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression StatementSlots Statements StatementTrace
  StatementRaise CatchSource CatchTrace CatchHeap CatchProgram CatchCalls CatchGuards.

Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation body s := (evaluate_statement effective checked_context catch_table s catch_names).
Local Notation arms := (clauses_effect effective checked_context catch_table
  inactive_unavailable catch_model catch_scope catch_names 13).

Lemma protected_call c :
  transition_at (body catch_scope (return_argument "fail" "x") (catch_args c))
    unlinked (catch_args c,call_answer catch_scope (body_fn c) 13) unlinked.
Proof.
  have H := handler_call_exact catch_scope (catch_args c) "fail" "x" (body_fn c) 13 unlinked
    eq_refl eq_refl.
  by destruct c.
Qed.

Lemma clauses_result c :
  c ≠ BodySuccess ->
  transition_at (arms first_arm (catch_args c)) unlinked (catch_result c) (catch_after c).
Proof.
  intros Hfail.
  have Hfirst := target_exact (catch_args c) "probe" "first" (probe_fn c) (first_pattern c)
    eq_refl eq_refl.
  have Hsecond := target_exact (catch_args c) "echo" "second" 8 (next_pattern c)
    eq_refl eq_refl.
  have Hhit := handler_call_exact caught (catch_args c) "echo" "x" 8 13 unlinked eq_refl eq_refl.
  have Hlate := handler_call_exact caught (catch_args c) "echo" "second" 8 (next_pattern c)
    unlinked eq_refl eq_refl.
  apply (select_at _ _ _ _ _ _ _ _ _ _ Hfirst).
  destruct c.
  - done.
  - exact Hhit.
  - exact Hhit.
  - apply (select_at _ _ _ _ _ _ _ _ _ _ Hsecond). exact Hlate.
  - apply (select_at _ _ _ _ _ _ _ _ _ _ Hsecond).
    intros r t. by apply raise_same.
  - done.
  - done.
  - done.
Qed.

Local Lemma catch_case_eq_dec (x y : catch_case) : {x = y} + {x ≠ y}.
Proof. decide equality. Qed.

Theorem catch_exact c :
  transition_at (catch_action (catch_args c)) unlinked (catch_result c) (catch_after c).
Proof.
  have H := protected_call c. destruct (catch_case_eq_dec c BodySuccess) as [->|Hfail].
  - apply returned_at. exact H.
  - eapply recovered_at with (ys:=catch_args c) (e:=13) (u:=unlinked).
    + by destruct c.
    + by apply clauses_result.
Qed.

(* No re-raise or error from the body is relabelled as a target
   failure. Exactly the two kinds of new errors gain a context. *)
Lemma escaping_context c e :
  catch_answer c = Raised e ->
  (e = 13 ∧ catch_after c = unlinked) ∨
  (e ≠ 13 ∧ context_of (catch_after c) e = Some 13).
Proof. destruct c; intros [= <-]; [by left|right..]; done. Qed.
