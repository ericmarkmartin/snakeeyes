From Stdlib Require Import ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Mutation.
Local Open Scope Z_scope.

(* The public contracts need no particular probe order. A binding
   supplies its own cursor and indexing policy for each table family. *)
Record probe_order (P : Type) := {
  initial : table_kind -> Z -> Z -> P;
  advance : table_kind -> Z -> P -> P;
  at_bucket : P -> Z
}.
Arguments initial {P} _.
Arguments advance {P} _.
Arguments at_bucket {P} _.

Record perturb_cursor := Perturb {
  origin : Z;
  perturb : Z;
  offset : Z
}.

(* CPython 3.13, with size_t the unsigned counterpart of Py_ssize_t.
   Capacities are powers of two dividing the unsigned modulus. Taking
   the remainder expresses masking off the high bits, including any
   high bits lost when the recurrence wraps at the machine width. *)
Definition first_bucket maximum (_ : table_kind) capacity hash :=
  let bits := hash mod (2*(maximum+1)) in
  Perturb (bits mod capacity) bits 0.

Definition linear_limit kind := match kind with Dictionary => 0 | SetTable => 9 end.

Definition next_bucket kind capacity p :=
  let limit := linear_limit kind in
  if ((origin p + limit <? capacity) && (offset p <? limit))%bool then
    Perturb (origin p) (perturb p) (offset p + 1)
  else
    let high := perturb p / 32 in
    Perturb ((origin p * 5 + high + 1) mod capacity) high 0.

Definition bucket p := origin p + offset p.
Definition cpython_order maximum : probe_order perturb_cursor :=
  {| initial := first_bucket maximum; advance := next_bucket; at_bucket := bucket |}.

Definition cursor_valid capacity p := 0 <= origin p /\ 0 <= offset p /\ bucket p < capacity.

Lemma first_valid maximum kind capacity hash :
  0 < capacity -> cursor_valid capacity (first_bucket maximum kind capacity hash).
Proof.
  intros Hcap. have Hbound := Z.mod_pos_bound (hash mod (2*(maximum+1))) capacity Hcap.
  unfold cursor_valid, bucket, first_bucket. cbn [origin offset]. lia.
Qed.

Lemma next_valid kind capacity p :
  0 < capacity -> cursor_valid capacity p -> cursor_valid capacity (next_bucket kind capacity p).
Proof.
  intros Hcap (Horigin & Hoffset & Hlast). unfold next_bucket.
  destruct ((origin p + linear_limit kind <? capacity) && (offset p <? linear_limit kind))%bool eqn:Hlinear.
  - apply Bool.andb_true_iff in Hlinear as [Hfits Hnext].
    apply Z.ltb_lt in Hfits. apply Z.ltb_lt in Hnext. rewrite /cursor_valid /bucket /=. lia.
  - have Hbound := Z.mod_pos_bound (origin p * 5 + perturb p / 32 + 1) capacity Hcap.
    rewrite /cursor_valid /bucket /=. lia.
Qed.

Lemma valid_address capacity p :
  cursor_valid capacity p -> 0 <= bucket p < capacity.
Proof. rewrite /cursor_valid /bucket. lia. Qed.

Example negative_hash :
  first_bucket (2^63-1) Dictionary 8 (-2) = Perturb 6 (2^64-2) 0.
Proof. reflexivity. Qed.

Example linear_block :
  next_bucket SetTable 16 (Perturb 6 38 8) = Perturb 6 38 9 /\
  next_bucket SetTable 16 (Perturb 6 38 9) = Perturb 0 1 0 /\
  next_bucket SetTable 16 (Perturb 7 39 0) = Perturb 5 1 0.
Proof. repeat split. Qed.
