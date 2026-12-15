From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Mutation
  ProbeOrder HashProbe DictUpdate ProbeOverride.

(* Query 4 and incoming value 9 are both borrowed. The setter takes
   two temporary strong references and does not publish either one
   until the last equality callback and any retries have finished. *)
Definition set_row w key value := emit w (Updated (Some (key,value))).
Definition delete_row w := emit w (Updated None).
Definition dropped obj err w := emit w (DropWrite obj err).

(* On replacement, old value 13 sees the newly installed value 9
   before overwriting it. On deletion, the resident's finalizer sees
   the empty table and inserts the query. The value's finalizer sees
   that insertion and replaces its value. *)
Definition finish obj err w :=
  let last := dropped obj err w in
  match mode w,obj,err,last_update w with
  | ReplaceValue,13,None,Some (Some (3,9)) => set_row last 3 11
  | Resize,3,None,Some None => set_row (hash_again last) 4 8
  | Resize,12,None,Some (Some (4,8)) => set_row (hash_again last) 4 9
  | _,_,_,_ => last
  end.

Definition insertion (oom : bool) key value : effect world unit failure := λ w out after,
  if oom then out = Raised AllocationFailure /\ after = w
  else out = Returned tt /\ after = set_row w key value.

Definition updates (oom : bool) : update_model world nat perturb_cursor failure (2^63-1) := {|
  DictUpdate.probes := ProbeOverride.probes;
  writable := λ _ x, x = 2;
  retain_pair := λ _ _ w after, after = w;
  empty_keys := λ _ _, false;
  add_entry := λ _ key value _, insertion oom key value;
  change_entry := λ _ resident _ value w after,
    after = match value with Some v => set_row w resident v | None => delete_row w end;
  missing_key := λ key w e after, e = KeyFailure /\ after = emit w (Missing key);
  release := λ obj err w after, after = finish obj err w
|}.

Definition base : write_model world nat failure := {|
  is_unicode := λ _ _, False;
  is_dictionary := λ _ _, False;
  write_slots := λ _ _ _, false;
  write_effect := λ _ _ _ _ _ _ _, False
|}.
Definition writes oom := dictionary_writes (updates oom) base.
Definition where_found s := match s with
  | HashFailure => HashFailed KeyFailure
  | _ => Probed h (expected Dictionary s)
  end.

Lemma destination_at oom value s :
  search_at (updates oom) 2 4 value (start s) (where_found s) (final s).
Proof.
  have Hcases : s = HashFailure \/ s ≠ HashFailure by destruct s; auto; right; discriminate.
  destruct Hcases as [->|Hmode].
  - apply hash_failed_at. exact hash_failure.
  - have Hd : where_found s = Probed h (expected Dictionary s) by destruct s.
    rewrite Hd. apply (probed_at _ _ _ _ _ _ (hashed s)).
    + by apply hash_success.
    + by destruct value.
    + exact (all_probes Dictionary s).
Qed.

Definition set_status (oom : bool) s : api_result unit failure :=
  match s with
  | HashFailure | EqualityFailure => Raised KeyFailure
  | RemoveEntry => if oom then Raised AllocationFailure else Returned tt
  | _ => Returned tt
  end.

Definition set_installed (oom : bool) s :=
  match s with
  | HashFailure | EqualityFailure => final s
  | RemoveEntry => if oom then final s else set_row (final s) 4 9
  | Reinsert => set_row (final s) 4 9
  | _ => set_row (final s) 3 9
  end.

Definition after_set (oom : bool) s :=
  let w := set_installed oom s in
  match s with
  | ReplaceValue => dropped 4 None (set_row (dropped 13 None w) 3 11)
  | Resize => dropped 4 None (dropped 12 None w)
  | Reinsert => dropped 4 None (dropped 13 None w)
  | HashFailure => dropped 9 (Some KeyFailure) (dropped 4 (Some KeyFailure) w)
  | EqualityFailure => dropped 4 (Some KeyFailure) (dropped 9 (Some KeyFailure) w)
  | RemoveEntry =>
      if oom then dropped 4 (Some AllocationFailure) (dropped 9 (Some AllocationFailure) w)
      else w
  end.

Lemma exact_releases oom items err w after :
  release_all (release (updates oom)) items err w after <->
  after = fold_left (λ mid obj, finish obj err mid) items w.
Proof.
  revert w. induction items as [|obj rest IH]; intros w; first done.
  split.
  - intros (mid & -> & Htail). by apply IH.
  - intros Htail. exists (finish obj err w). split; first done. by apply IH.
Qed.

Lemma set_final oom s :
  fold_left (λ mid obj, finish obj (pending (set_status oom s)) mid)
    (releases 4 (Some 9) (where_found s) (set_status oom s)) (set_installed oom s) =
  after_set oom s.
Proof. destruct s,oom; vm_compute; reflexivity. Qed.

Lemma set_at oom s :
  effect_at (write_call (writes oom) DictWrite 2 4 (Some 9))
    (start s) (set_status oom s) (after_set oom s).
Proof.
  intros out after. rewrite dict_write_exact.
  apply (write_at _ _ _ _ _ (start s) (where_found s) (final s) _ (set_installed oom s)).
  - by intros.
  - apply destination_at.
  - by destruct s,oom.
  - intros last. by rewrite exact_releases set_final.
Qed.

Definition delete_status s : api_result unit failure :=
  match s with
  | RemoveEntry | HashFailure | EqualityFailure => Raised KeyFailure
  | _ => Returned tt
  end.

Definition delete_installed s :=
  match s with
  | RemoveEntry => emit (final s) (Missing 4)
  | HashFailure | EqualityFailure => final s
  | _ => delete_row (final s)
  end.

Definition reappeared := set_row (hash_again (dropped 3 None (delete_installed Resize))) 4 8.

Definition after_delete s :=
  let w := delete_installed s in
  match s with
  | ReplaceValue => dropped 13 None (dropped 3 None w)
  | Resize => set_row (hash_again (dropped 12 None reappeared)) 4 9
  | Reinsert => dropped 13 None (dropped 4 None w)
  | _ => w
  end.

Lemma delete_final s :
  fold_left (λ mid obj, finish obj (pending (delete_status s)) mid)
    (releases 4 None (where_found s) (delete_status s)) (delete_installed s) =
  after_delete s.
Proof. destruct s; vm_compute; reflexivity. Qed.

Lemma delete_at oom s :
  effect_at (write_call (writes oom) DictWrite 2 4 None)
    (start s) (delete_status s) (after_delete s).
Proof.
  intros out after. rewrite dict_write_exact.
  apply (write_at _ _ _ _ _ (start s) (where_found s) (final s) _ (delete_installed s)).
  - by intros.
  - apply destination_at.
  - destruct s; try done. intros r last. split.
    + by intros (e & -> & -> & ->).
    + intros [-> ->]. by exists KeyFailure.
  - intros last. by rewrite exact_releases delete_final.
Qed.


Definition present w k v := active_pair (current_table Dictionary w 2) (k,v).

Lemma replacement_can_change_again :
  present (set_installed false ReplaceValue) 3 9 /\
  present (after_set false ReplaceValue) 3 11 /\
  last_update (after_set false ReplaceValue) = Some (Some (3,11)).
Proof.
  split; [exists 0,(HashEntry 3 2%Z (Some 9))|split; [exists 0,(HashEntry 3 2%Z (Some 11))|]];
    vm_compute; easy.
Qed.

Lemma removed_then_added :
  present (after_set false RemoveEntry) 4 9 /\
  present (after_set false Reinsert) 4 9 /\
  present (after_set true Resize) 3 9.
Proof.
  repeat split; [exists 1,(HashEntry 4 2%Z (Some 9))|exists 1,(HashEntry 4 2%Z (Some 9))|
    exists 0,(HashEntry 3 2%Z (Some 9))]; vm_compute; easy.
Qed.

Lemma deletion_repopulates :
  (forall k v, ~ present (delete_installed Resize) k v) /\
  present reappeared 4 8 /\ present (after_delete Resize) 4 9.
Proof.
  split; first by intros k v (i & r & Hrow & _); discriminate.
  split; [exists 1,(HashEntry 4 2%Z (Some 8))|exists 1,(HashEntry 4 2%Z (Some 9))];
    vm_compute; easy.
Qed.

Lemma nested_calls :
  exists first second,
    compute_hash ProbeOverride.probes 4
      (dropped 3 None (delete_installed Resize)) (Returned h) first /\
    reappeared = set_row first 4 8 /\
    compute_hash ProbeOverride.probes 4
      (dropped 12 None reappeared) (Returned h) second /\
    after_delete Resize = set_row second 4 9.
Proof.
  exists (hash_again (dropped 3 None (delete_installed Resize))),
         (hash_again (dropped 12 None reappeared)).
  split; [|split; [done|split; last done]]; apply repeated_hash; done.
Qed.

(* Allocation failure in an initially empty dictionary consumes the
   two extra references in the opposite order from a normal miss. *)
Definition blank : hash_table nat := HashTable 0 1 (λ _, EmptyBucket) (λ _, None).
Definition blank_probes : probe_protocol world nat perturb_cursor failure (2^63-1) := {|
  order := order ProbeOverride.probes;
  contents := λ _ _ _, blank;
  compute_hash := compute_hash ProbeOverride.probes;
  comparison := comparison ProbeOverride.probes;
  local_equal := local_equal ProbeOverride.probes;
  release_key := release_key ProbeOverride.probes
|}.
Definition initially_empty : update_model world nat perturb_cursor failure (2^63-1) := {|
  DictUpdate.probes := blank_probes;
  writable := writable (updates true);
  retain_pair := retain_pair (updates true);
  empty_keys := λ _ _, true;
  add_entry := add_entry (updates true);
  change_entry := change_entry (updates true);
  missing_key := missing_key (updates true);
  release := release (updates true)
|}.
Definition empty_failure :=
  dropped 9 (Some AllocationFailure) (dropped 4 (Some AllocationFailure) (hashed RemoveEntry)).

Lemma empty_allocation :
  effect_at (write_call (dictionary_writes initially_empty base) DictWrite 2 4 (Some 9))
    (start RemoveEntry) (Raised AllocationFailure) empty_failure.
Proof.
  intros out after. rewrite dict_write_exact.
  apply (write_at _ _ _ _ _ (start RemoveEntry) (EmptyKeys h) (hashed RemoveEntry) _
    (hashed RemoveEntry)).
  - by intros.
  - apply empty_keys_at; last done. by apply hash_success.
  - by intros.
  - intros last.
    change (release_all (release (updates true)) [4;9] (Some AllocationFailure)
      (hashed RemoveEntry) last <-> last = empty_failure).
    rewrite exact_releases. vm_compute. easy.
Qed.
