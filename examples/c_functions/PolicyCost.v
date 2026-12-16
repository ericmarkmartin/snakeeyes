From caesium Require Import notation.
From SnakeEyes.Palladium Require Import CallbackFrames NestedCalls NestedFrames.
From SnakeEyes.Examples.CFunctions Require Import NestedExecution PolicyBounds PolicyTrace.

Local Open Scope nat_scope.

Lemma policy_maximum depth fails enabled :
  callback_pairs depth fails enabled ≤ S (S depth).
Proof.
  unfold callback_pairs. generalize (S depth). intros n. induction n as [|i IH].
  - cbn [inner_pairs]. unfold charge_pair. case_match; lia.
  - cbn [inner_pairs]. unfold charge_pair at 1. case_match; lia.
Qed.

Lemma python_pairs depth fails :
  callback_pairs depth fails PythonCallbacks.all = 0.
Proof.
  unfold callback_pairs. generalize (S depth). intros n. induction n as [|n IH]; last exact IH.
  by destruct fails.
Qed.

Lemma native_pairs depth fails :
  callback_pairs depth fails PythonCallbacks.none = S (S depth).
Proof.
  unfold callback_pairs. generalize (S depth). intros n. induction n as [|n IH].
  - by destruct fails.
  - exact (f_equal S IH).
Qed.

(* Every pair of consecutive thunks holds just one native Relay.
   Echo is native. On the error branch argument 8 chooses Python. *)
Lemma alternate_pairs depth fails :
  callback_pairs depth fails alternate = Nat.div2 (S depth) + (if fails then 0 else 1).
Proof.
  unfold callback_pairs. generalize (S depth).
  intros n. induction n as [n IH] using (well_founded_induction lt_wf).
  destruct n as [|[|i]]; [by destruct fails|by destruct fails|].
  cbn [inner_pairs Nat.div2]. rewrite (IH i ltac:(lia)).
  unfold charge_pair, alternate, thunk_id.
  rewrite Nat.add_succ_r Nat.even_succ -Nat.negb_even. by destruct (Nat.even (16 + i)).
Qed.

Lemma native_retains fails log :
  policy_log fails PythonCallbacks.none log = retained_result fails log.
Proof. by destruct fails. Qed.

Lemma python_retains fails log : policy_log fails PythonCallbacks.all log = log.
Proof. by destruct fails. Qed.
