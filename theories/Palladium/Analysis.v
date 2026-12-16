From Stdlib Require Import Bool ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Indexed Result Length SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences.

(* One published sequence, any number of aliases and a separate
   immutable scalar stack. A missing fact is unknown. In particular
   it does not mean that a slot is absent. *)
Record facts := Facts {
  stored_count : option nat;
  known_slot : option length_slot
}.

Inductive precision := TrackUpdates | ForgetWrites.

Definition writes_payload f :=
  match f with AppendSelf | TryAppendSelf | ClearList => true | _ => false end.
Definition writes_slot f :=
  match f with Install _ | Reconfigure => true | _ => false end.
Definition may_raise f :=
  match f with AbortCall | MayFail | TryAppendSelf => true | _ => false end.
Definition allowed family f :=
  match family with TuplePayload => negb (writes_payload f) | ListPayload => true end.

(* Describe the normal continuation of a call. Both policies forget
   the slot on arbitrary reconfiguration. Scalars are snapshots. *)
Definition count_after mode f before :=
  match mode with
  | ForgetWrites => if writes_payload f then None else before
  | TrackUpdates =>
      match f with
      | AppendSelf | TryAppendSelf => S <$> before
      | ClearList => Some 0
      | _ => before
      end
  end.

Definition slot_after mode f before :=
  match mode with
  | ForgetWrites => if writes_slot f then None else before
  | TrackUpdates =>
      match f with Install k => Some k | Reconfigure => None | _ => before end
  end.

Definition update_facts mode f info :=
  Facts (count_after mode f (stored_count info)) (slot_after mode f (known_slot info)).

Definition predicts_count {Id} (items : list Id) (known : option nat) :=
  match known with None => True | Some n => length items = n end.

Definition next_items {Id} f (x : Id) (items : list Id) :=
  match f with AppendSelf | TryAppendSelf => items ++ [x] | ClearList => [] | _ => items end.

Lemma update_count {Id} mode f (x : Id) items known :
  predicts_count items known ->
  predicts_count (next_items f x items) (count_after mode f known).
Proof.
  destruct mode, f, known; simpl; try done;
    rewrite length_app /=; intros; lia.
Qed.

Record interval := Interval { lower_bound : Z; upper_bound : Z }.
Definition singleton_range z := Interval z z.
Definition contains (r : interval) z := (lower_bound r <= z <= upper_bound r)%Z.
Definition registers (rs : list interval) (zs : list Z) := Forall2 contains rs zs.

(* None in the success component rules out normal return. The
   exception bit always refers to this model's reserved fault. *)
Record report := Report {
  success : option interval;
  exceptional : bool
}.
Definition succeeds r := Report (Some r) false.
Definition single_value z := succeeds (singleton_range z).
Definition only_error := Report None true.
Definition add_error b r := Report (success r) (b || exceptional r).
Definition covers r z := match success r with None => False | Some i => contains i z end.
Definition admits {Id} (fault : Id) r (out : outcome Id) :=
  match out with
  | Returned z => covers r z
  | Raised e => exceptional r = true ∧ e = fault
  end.
Definition included a b :=
  (∀ z, covers a z -> covers b z) ∧ (exceptional a = true -> exceptional b = true).

Definition both_ranges a b :=
  match a, b with
  | Some x, Some y => Some (Interval (Z.min (lower_bound x) (lower_bound y))
      (Z.max (upper_bound x) (upper_bound y)))
  | Some _, None => a
  | None, _ => b
  end.
Definition join_report a b :=
  Report (both_ranges (success a) (success b)) (exceptional a || exceptional b).

Lemma covered_by_join a b :
  included a (join_report a b) ∧ included b (join_report a b).
Proof.
  unfold included, covers, join_report, contains.
  destruct a as [[x|] ex], b as [[y|] ey]; simpl;
    repeat split; intros; try tauto; try lia; by apply orb_true_iff; auto.
Qed.

Lemma added_error b r : included r (add_error b r).
Proof. split; first done. simpl. intros ->. by rewrite orb_true_r. Qed.

Lemma included_result {Id} (fault : Id) a b out :
  included a b -> admits fault a out -> admits fault b out.
Proof. destruct out; simpl; firstorder. Qed.

Definition count_result (limit : Z) n :=
  if Z.leb (Z.of_nat n) limit then single_value (Z.of_nat n) else only_error.

Definition measure (limit : Z) info :=
  let unknown := Report (Some (Interval 0 limit)) true in
  match known_slot info with
  | Some StoredLength =>
      match stored_count info with
      | Some n => count_result limit n
      | None => unknown
      end
  | Some (Override n) => count_result limit n
  | Some RaisingLength => only_error
  | None => unknown
  end.

Lemma count_sound {Id} limit (fault : Id) n :
  admits fault (count_result limit n) (length_result (checked_length limit fault n)).
Proof.
  rewrite /count_result. destruct (Z.leb_spec (Z.of_nat n) limit).
  - rewrite checked_value; last done. unfold admits, covers, contains. simpl. lia.
  - rewrite /checked_length. destruct (decide _); [lia|done].
Qed.

Lemma unknown_sound {Id} `{Countable Id} limit (fault : Id) w x :
  admits fault (Report (Some (Interval 0 limit)) true)
    (length_result (inspect_length limit fault w x)).
Proof.
  destruct (inspect_length limit fault w x) as [n|e] eqn:Hr.
  - split; [apply length_nonnegative|apply Ssize.ssize_range].
  - split; first done. by eapply inspection_failure.
Qed.


Lemma measurement_sound {Id} `{Countable Id} limit (fault : Id) w x header family items info :
  consistent (storage w) ->
  payloads (storage w) !! x = Some (header, Published family items) ->
  predicts_count items (stored_count info) ->
  (match known_slot info with
   | Some k => slots w !! sequence_class header = Some k | None => True end) ->
  admits fault (measure limit info) (length_result (inspect_length limit fault w x)).
Proof.
  intros Hok Hrow Hn Hslot. destruct info as [n [k|]]; last apply unknown_sound.
  destruct k as [|answer|].
  - destruct n as [actual|]; last apply unknown_sound.
    simpl in Hn. subst actual.
    rewrite (published_length limit fault w x header family items StoredLength Hok Hrow Hslot).
    apply count_sound.
  - rewrite (published_length limit fault w x header family items (Override answer) Hok Hrow Hslot).
    apply count_sound.
  - by rewrite (published_length limit fault w x header family items RaisingLength Hok Hrow Hslot).
Qed.

(* A client may ask for one exact normal return. An interval with a
   possible exception cannot discharge that goal, even if both of
   its endpoints equal the requested number. *)
Definition proves_value (r : report) z :=
  match success r with
  | Some i => negb (exceptional r) && Z.eqb (lower_bound i) z && Z.eqb (upper_bound i) z
  | None => false
  end.

Lemma proves_value_sound {Id} (fault : Id) r z out :
  proves_value r z = true -> admits fault r out -> out = Returned z.
Proof.
  destruct r as [[[lo hi]|] err]; last discriminate.
  simpl. rewrite !andb_true_iff negb_true_iff !Z.eqb_eq.
  intros [[Herr Hlo] Hhi]. simpl in Herr, Hlo, Hhi. subst err lo hi. destruct out as [n|e]; simpl.
  - unfold covers, contains. simpl. intros. f_equal. lia.
  - by intros [He _].
Qed.
