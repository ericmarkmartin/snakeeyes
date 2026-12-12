From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Ssize.
Local Open Scope Z_scope.

Inductive conversion_error := IntegerRequired | SsizeOverflow.

(* The view contains the integer payload, including for int subclasses.
   None denotes a live object outside the integer family. *)
Definition as_ssize (m : Z) (payload : option Z) : api_result (py_ssize_t m) conversion_error :=
  match payload with
  | None => Raised IntegerRequired
  | Some n =>
      match Z_le_dec (-(m + 1)) n, Z_le_dec n m with
      | left lower, left upper =>
          Returned {| ssize_value := n; ssize_range := conj lower upper |}
      | _, _ => Raised SsizeOverflow
      end
  end.

Lemma as_ssize_fits m n :
  -(m + 1) <= n <= m ->
  exists value, as_ssize m (Some n) = Returned value /\ ssize_value value = n.
Proof.
  intros [Hlo Hhi]. unfold as_ssize.
  destruct (Z_le_dec (-(m+1)) n), (Z_le_dec n m); try contradiction. eauto.
Qed.

Lemma as_ssize_overflow m n :
  ~ (-(m + 1) <= n <= m) -> as_ssize m (Some n) = Raised SsizeOverflow.
Proof.
  intros H. unfold as_ssize. destruct (Z_le_dec (-(m+1)) n), (Z_le_dec n m); auto.
  exfalso. auto.
Qed.
