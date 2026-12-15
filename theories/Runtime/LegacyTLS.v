From Stdlib Require Import ZArith Lia ssreflect.

(* Pinned pthread targets without an int-compatible key type always
   reject creation. On a compatible target, allocation or conversion
   to a nonnegative int can still fail. *)
Inductive legacy_platform := UnsupportedTLS | IntKeys.
Inductive clear_policy := ClearSucceeds | ClearMayFail.

Definition key_result {K : Type} (platform : legacy_platform) (out : option K) :=
  match out with None => True | Some _ => platform = IntKeys end.

Definition legacy_number {K : Type} (number : K -> Z) (out : option K) :=
  match out with None => (-1)%Z | Some k => number k end.

Definition cleared_value {A : Type} (policy : clear_policy) (empty old next : A) :=
  next = empty \/ policy = ClearMayFail /\ next = old.

Lemma unsupported_fails {K} (out : option K) :
  key_result UnsupportedTLS out -> out = None.
Proof. by destruct out. Qed.

Lemma invalid_number {K} (number : K -> Z) (out : option K) :
  (forall k, (0 <= number k)%Z) -> (legacy_number number out < 0)%Z <-> out = None.
Proof.
  intros Hpos. destruct out as [k|]; simpl.
  - specialize (Hpos k). split; [lia|discriminate].
  - split; [done|lia].
Qed.

Lemma cleared_empty {A} (old empty next : A) :
  cleared_value ClearSucceeds empty old next -> next = empty.
Proof. intros [->|[H _]]; done. Qed.

Lemma repeated_clear {A} policy (empty next : A) :
  cleared_value policy empty empty next -> next = empty.
Proof. by intros [->|[_ ->]]. Qed.
