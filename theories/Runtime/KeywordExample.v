From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph SequenceStorage DictWalk
  DictStorage IdentityTable DictStorageUpdate GraphCursor GraphKeywords.

(* A small heap with one dictionary, ordinary Unicode and a subclass,
   an unrelated key, and separate TypeError and SystemError reserves. *)
Definition cls (bases : list nat) := Some (ObjectRecord 0 (ClassBases bases) ∅ []).
Definition obj (kind : nat) := Some (ObjectRecord kind Ordinary ∅ []).
Definition records : object_heap nat := list_to_map [
  (0,cls []); (1,cls []); (2,cls [1]); (3,cls []);
  (4,cls []); (5,cls []); (6,cls []); (7,cls []);
  (8,obj 4); (9,obj 5); (10,obj 1); (11,obj 2); (12,obj 13);
  (13,cls []); (15,obj 7); (16,obj 17); (17,cls [])
].
Definition string_family (c : nat) := Nat.eqb c 1 || Nat.eqb c 2.
Definition profile := readings string_family 8 9.
Definition header := SequenceHeader 3 ∅ [].
Definition cells := [None; Some (10,12); None; Some (11,14); None].
Definition initial :=
  put_dictionary (DictionaryWorld (SequenceWorld records ∅) ∅) 14 header cells.
Definition inserted := result_world initial 14 12 (Some 14).
Definition restored := result_world inserted 14 12 None.
Definition outcome := verdict string_family 8 9.

Lemma closed : heap_closed (sequence_heap (sequence_part initial)).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma valid : allowed 14 initial 14.
Proof.
  split; first done. exists header,cells. split; first done.
  change (NoDup [10;11]). repeat constructor; set_solver.
Qed.

Lemma accepted_names :
  outcome initial 14 = Returned tt /\ outcome inserted 14 = Raised 8 /\
  outcome restored 14 = Returned tt /\ outcome restored 12 = Raised 9.
Proof. vm_compute. by repeat split. Qed.

(* Deleting a non-string key leaves an extra hole and restores the
   original live projection. *)
Lemma recovered_keys :
  stored_cells restored 14 = Some (cells ++ [None]) /\
  stored_entries restored 14 = stored_entries initial 14.
Proof. vm_compute. by split. Qed.
