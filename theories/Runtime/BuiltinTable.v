From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Text.
Import ListNotations.
Local Open Scope Z_scope.

Record builtin (F : Type) := Entry {
  spelling : text;
  initializer : F
}.
Arguments Entry {F} _ _.
Arguments spelling {F} _.
Arguments initializer {F} _.

Definition valid_name : text -> Prop := Forall (fun c => 0 < c < 128).
Inductive outcome := Added | NoSpace.
Inductive progress := Neither | FirstOnly | Both.
Definition second_result out := match out with Added => Both | NoSpace => FirstOnly end.

Section Table.
  Context {F : Type}.
  Implicit Types (t : list (builtin F)) (item : builtin F).

  (* Capacity is measured in slots. A successful extension requires one
     slot for the new entry and one for the trailing null sentinel. The
     allocator can still fail even when the size computation fits. *)
  Definition allowed capacity t out :=
    match out with
    | Added => Z.of_nat (length t) + 2 <= capacity
    | NoSpace => True
    end.

  Definition extend t item out :=
    match out with Added => t ++ [item] | NoSpace => t end.

  Definition pair_allowed capacity t item progress :=
    match progress with
    | Neither => True
    | FirstOnly => allowed capacity t Added
    | Both => allowed capacity t Added /\ allowed capacity (t ++ [item]) Added
    end.

  Definition paired t (first second : builtin F) progress :=
    match progress with
    | Neither => t
    | FirstOnly => t ++ [first]
    | Both => t ++ [first; second]
    end.

  (* The initial built-in lookup scans through the entire table and
     updates the candidate for every matching name. This selection
     concerns a fresh load, before an extension cache can intervene. *)
  Definition select (key : text) t :=
    fold_left (fun found item =>
      match list_eq_dec Z.eq_dec key (spelling item) with
      | left _ => Some (initializer item) | right _ => found end) t None.

  Lemma full capacity t out :
    capacity < Z.of_nat (length t) + 2 -> allowed capacity t out -> out = NoSpace.
  Proof.
    intros Hno H. destruct out; last done. exfalso. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Hno H)).
  Qed.

  Lemma last_match t key f : select key (t ++ [Entry key f]) = Some f.
  Proof.
    unfold select. rewrite fold_left_app. simpl. destruct (list_eq_dec Z.eq_dec key key); done.
  Qed.

  Lemma unrelated t key item :
    key <> spelling item -> select key (t ++ [item]) = select key t.
  Proof.
    intros H. unfold select. rewrite fold_left_app. simpl.
    destruct (list_eq_dec Z.eq_dec key (spelling item)); done.
  Qed.

  Lemma pair_outcome t name (f g : F) progress :
    select name (paired t (Entry name f) (Entry name g) progress) =
      match progress with Neither => select name t | FirstOnly => Some f | Both => Some g end.
  Proof.
    destruct progress; simpl; [done|apply last_match|].
    change (select name (t ++ ([Entry name f] ++ [Entry name g])) = Some g).
    rewrite app_assoc. apply last_match.
  Qed.
End Table.
