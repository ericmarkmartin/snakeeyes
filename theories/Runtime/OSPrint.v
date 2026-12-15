From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Text StringFormat.
Import ListNotations.
Local Open Scope Z_scope.

(* Capacity excludes the compulsory terminator. This profile follows
   the public precondition 0 < size < INT_MAX on the pinned platform. *)
Definition permitted (capacity : nat) :=
  Z.of_nat (S capacity) < 2147483647.

Definition formatter (W : Type) :=
  nat -> template -> text -> W -> Z -> text -> W -> Prop.

(* A libc specialization can track errno and failure conditions.
   The public API guarantees the following even without such facts. *)
Definition printed {W} (platform : formatter W) capacity pat arg w code contents after :=
  platform capacity pat arg w code contents after /\
  bounded capacity (bytes pat arg) code contents.

Section Formatting.
  Context {W : Type}.
  Variable platform : formatter W.

  Lemma successful capacity pat arg w code contents after :
    printed platform capacity pat arg w code contents after -> 0 <= code ->
    code = Z.of_nat (length (bytes pat arg)) /\
    contents = firstn capacity (bytes pat arg).
  Proof. intros [_ [[H [_ Hprefix]]|[Hneg _]]] Hcode; [auto|lia]. Qed.

  Lemma fits capacity pat arg w code contents after :
    printed platform capacity pat arg w code contents after ->
    0 <= code < Z.of_nat (S capacity) ->
    contents = bytes pat arg /\ code = Z.of_nat (length contents).
  Proof.
    intros H [Hlo Hhi].
    destruct (successful _ _ _ _ _ _ _ H Hlo) as [-> ->].
    rewrite firstn_all2 by lia. auto.
  Qed.

  Lemma retry capacity pat arg w code contents after larger code' contents' final :
    printed platform capacity pat arg w code contents after ->
    printed platform larger pat arg after code' contents' final ->
    Z.of_nat (S capacity) <= code -> code <= Z.of_nat larger -> 0 <= code' ->
    code' = code /\ length contents = capacity /\
    contents' = bytes pat arg /\ firstn capacity contents' = contents.
  Proof.
    intros H1 H2 Hshort Hlarge Hcode'.
    destruct (successful _ _ _ _ _ _ _ H1 ltac:(lia)) as [Hcode ->].
    destruct (successful _ _ _ _ _ _ _ H2 Hcode') as [Hend ->].
    replace (firstn larger (bytes pat arg)) with (bytes pat arg) by
      (symmetry; apply firstn_all2; lia).
    rewrite length_firstn.
    repeat split; lia.
  Qed.

  Lemma no_payload pat arg w code contents after :
    printed platform 0 pat arg w code contents after -> contents = [].
  Proof.
    intros [_ H]. pose proof (bounded_length _ _ _ _ H).
    destruct contents; [reflexivity|simpl in *; lia].
  Qed.
End Formatting.
