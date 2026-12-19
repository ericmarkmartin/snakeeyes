From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ContextCases ArgsFinalizer ArgumentSwap
  ArgumentOrder ArgumentDisposal.
From SnakeEyes.CPython Require Import ExactDisplay ArgumentDropPlan.

Local Open Scope Z_scope.

(* The two anonymous tuple elements are identities 7 and 8 in the
   finite heap. Neither changes hands during the call. *)
Definition start_counts (twice : bool) : list (nat * Z) :=
  [(0%nat,max_int u32); (singleton,max_int u32);
   (src,2); (old,1); (payload,if twice then 2 else 1);
   (target,2); (spare,3); (7%nat,1); (8%nat,1)].

Definition end_counts (targets spares : Z) : list (nat * Z) :=
  [(0%nat,max_int u32); (singleton,max_int u32);
   (src,1); (target,targets); (spare,spares); (7%nat,1); (8%nat,1)].

Definition answer_counts order := end_counts (sample order 2 1) (sample order 3 4).

Local Notation shown := (displays_counts argument_outside argument_fixed).

Local Ltac check_snapshot :=
  split; [rewrite -(bool_decide_eq_true (NoDup _))|split]; by vm_compute.

Lemma start_snapshot twice : shown (before twice) rs (start_counts twice).
Proof. destruct twice; check_snapshot. Qed.

Lemma answer_snapshot order : shown removed (post order) (answer_counts order).
Proof. destruct order; check_snapshot. Qed.

Lemma closed_snapshot : shown removed rs (end_counts 1 3).
Proof. check_snapshot. Qed.
