From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
Import ListNotations.
Local Open Scope nat_scope.

(* A mathematical capacity is a number of slots. The allocator decides
   which requests it can represent and service on a particular target. *)
Definition initial kind n :=
  match kind with
  | ListPayload => 2 * ((n + 1) / 2)
  | TuplePayload => n
  end.

Definition list_space n :=
  if n =? 0 then 0 else 4 * ((n + n / 8 + 6) / 4).

Definition larger kind n :=
  match kind with
  | ListPayload => list_space (S n)
  | TuplePayload => (n + 10) + (n + 10) / 4
  end.

Definition before_store kind capacity used :=
  if used <? capacity then None else Some (larger kind capacity).

Definition before_finish kind capacity used :=
  match kind with
  | ListPayload => if used <? capacity / 2 then Some (list_space used) else None
  | TuplePayload => if used <? capacity then Some used else None
  end.

Definition chosen (capacity : nat) requested :=
  match requested with Some n => n | None => capacity end.

Lemma division_bounds x k :
  0 < k -> k * (x / k) <= x < k * (x / k) + k.
Proof.
  intros H. have He := Nat.div_mod x k ltac:(lia).
  have Hr := Nat.mod_upper_bound x k ltac:(lia). lia.
Qed.

Lemma initial_bounds kind n : n <= initial kind n <= S n.
Proof. have D := division_bounds (n + 1) 2 ltac:(lia). destruct kind; rewrite /initial; lia. Qed.

Lemma list_space_bound n :
  0 < n -> n + n / 8 + 3 <= list_space n <= n + n / 8 + 6.
Proof.
  intros H. have D := division_bounds (n + n / 8 + 6) 4 ltac:(lia). rewrite /list_space. destruct (n =? 0) eqn:Hz; last lia.
  apply Nat.eqb_eq in Hz. lia.
Qed.

Lemma list_space_fits n : n <= list_space n.
Proof. destruct n; [done|]. have H := list_space_bound (S n) ltac:(lia). lia. Qed.

Lemma list_aligned n : exists k, list_space n = 4 * k.
Proof. rewrite /list_space. destruct (n =? 0); [by exists 0|by eexists]. Qed.

Lemma grow_bounds kind n : S n <= larger kind n.
Proof. destruct kind; rewrite /larger; [apply list_space_fits|lia]. Qed.

Lemma store_fits kind capacity used :
  used <= capacity -> S used <= chosen capacity (before_store kind capacity used).
Proof.
  intros H. rewrite /before_store. destruct (used <? capacity) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. exact Hlt.
  - have Hgrow := grow_bounds kind capacity. unfold chosen. lia.
Qed.

Lemma finish_fits kind capacity used :
  used <= capacity -> used <= chosen capacity (before_finish kind capacity used).
Proof.
  intros H. destruct kind; rewrite /before_finish.
  - destruct (used <? capacity / 2); [apply list_space_fits|done].
  - by destruct (used <? capacity).
Qed.

Lemma tuple_trimmed capacity used :
  used <= capacity -> chosen capacity (before_finish TuplePayload capacity used) = used.
Proof.
  intros H. rewrite /before_finish. destruct (used <? capacity) eqn:Hlt; first done.
  apply Nat.ltb_ge in Hlt. unfold chosen. lia.
Qed.

Lemma hint_bounds {maximum} (n : length_value maximum) :
  (Z.of_nat (Z.to_nat (length_Z n)) = length_Z n)%Z.
Proof. apply Z2Nat.id. exact (length_nonnegative _ n). Qed.

Example requests :
  initial ListPayload 5 = 6 /\ initial TuplePayload 5 = 5 /\
  larger ListPayload 0 = 4 /\ larger TuplePayload 0 = 12 /\
  larger ListPayload 8 = 16 /\ larger TuplePayload 10 = 25 /\
  before_finish ListPayload 8 4 = None /\ before_finish ListPayload 8 3 = Some 8 /\
  before_finish TuplePayload 8 4 = Some 4.
Proof. vm_compute. repeat split; reflexivity. Qed.
