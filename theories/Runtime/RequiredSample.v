From Stdlib Require Import String ZArith Lia ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Result Effects Metadata ParseArgs
  ArgumentSlots ArgumentExample RequiredObject.

Definition pattern_for (both : bool) :=
  if both then Pattern 2 0 0 else Pattern 1 1 0.

Lemma pattern_valid t both bytes :
  matches (pattern_for both) bytes -> valid TupleInput (pattern_for both) bytes (Some (t : nat)).
Proof.
  intros Hm. split; first done. split; first by destruct both.
  split; first by destruct both; change (2 <= 8)%nat; lia.
  intros _. by exists t.
Qed.

Lemma pattern_size both : arity (pattern_for both) = 2%nat.
Proof. by destruct both. Qed.

Lemma pattern_minimum both : 0 < required (pattern_for both).
Proof. destruct both; simpl; lia. Qed.

Definition expected (k : sample) (both : bool) : report nat nat :=
  match k with
  | Empty => rejected typ
  | Single => if both then rejected typ else accepted [value]
  | Repeated => accepted [value;value]
  | Other => rejected system
  end.

(* Two distinct tuple items. A strong edge from the selected item
   can keep the other one alive without acquiring another root. *)
Inductive fixture := Original (k : sample) | Distinct (linked : bool).
Definition second := 7%nat.
Definition peer := ascii "peer"%string.
Definition linked_record := put_attribute (record 0 Ordinary) peer second.
Definition extended (linked : bool) : object_heap nat :=
  <[target := Some (record 5 (TupleItems [value;second]))]>
  (<[value := Some (if linked then linked_record else record 0 Ordinary)]>
  (<[second := Some (record 0 Ordinary)]> (snapshot Repeated))).

Definition input k :=
  match k with Original s => snapshot s | Distinct linked => extended linked end.

Definition observed k both : report nat nat :=
  match k with
  | Original s => expected s both
  | Distinct _ => accepted [value;second]
  end.

Definition answer k both : api_result nat nat :=
  match status (observed k both) with Returned _ => Returned value | Raised e => Raised e end.

Definition roots k both := reserved ⊎ {[+ result_id (answer k both) +]}.
Definition survivors k both := sweep (input k) (roots k both).
Definition losses k both := candidates (input k) (roots k both).

Lemma initialized k : heap_closed (input k).
Proof. destruct k as [s|b]; first by apply closed. apply check_closed_exact. by destruct b; vm_compute. Qed.

Lemma reachable k : rooted (input k) initial_roots.
Proof.
  destruct k as [s|b]; first by apply ready.
  intros x. rewrite /initial_roots /reserved !gmultiset_elem_of_disj_union
    !gmultiset_elem_of_singleton.
  intros [[-> | ->] | ->]; apply check_live_exact; by destruct b; vm_compute.
Qed.

Lemma report_exact k both :
  receipt system typ (pattern_for both) (input k) target = observed k both.
Proof. by destruct k as [s|b]; [destruct s|destruct b]; destruct both; vm_compute. Qed.

Lemma selection_exact k both :
  head_result system typ (pattern_for both) (input k) target = answer k both.
Proof.
  rewrite /head_result report_exact.
  by destruct k as [s|b]; [destruct s|destruct b]; destruct both.
Qed.

Lemma owner_lost k both : ∃ d, losses k both !! target = Some d.
Proof.
  destruct k as [s|b]; [destruct s|destruct b]; destruct both; eexists; by vm_compute.
Qed.

Lemma on_error k both e :
  answer k both = Raised e -> losses k both !! value = Some (record 0 Ordinary).
Proof.
  destruct k as [s|b]; [destruct s|destruct b]; destruct both; intros H; try done; vm_compute.
Qed.

Lemma on_success k both x :
  answer k both = Returned x -> x = value ∧ live (survivors k both) value.
Proof.
  destruct k as [s|b]; [destruct s|destruct b]; destruct both; intros H; try done.
  all: inversion H; split; [done|apply check_live_exact; by vm_compute].
Qed.

Lemma distinct_unlinked both :
  losses (Distinct false) both !! second = Some (record 0 Ordinary).
Proof. by destruct both; vm_compute. Qed.

Definition holds_peer h :=
  live h second ∧ object_at h value linked_record ∧ attributes linked_record !! peer = Some second.

Lemma distinct_linked both : holds_peer (survivors (Distinct true) both).
Proof.
  split; first by apply check_live_exact; destruct both; vm_compute.
  destruct both; vm_compute; by split.
Qed.

Lemma last_owner both :
  let after := survivors (Distinct true) both in
  candidates after reserved !! value = Some linked_record ∧
  candidates after reserved !! second = Some (record 0 Ordinary).
Proof. destruct both; vm_compute; by split. Qed.
