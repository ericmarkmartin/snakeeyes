From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes Methods
  Number HashInteger MethodHash Calls Comparison ComparisonTrace MethodComparison Mutation Dictionary
  ProbeOrder HashProbe TableLookup.

(* Container 2 starts with resident 3 and value 12. The query 4 shares
   its hash. The two methods are direct descriptors on class 1. *)
Inductive scenario := ReplaceValue | RemoveEntry | Resize | HashFailure | EqualityFailure | Reinsert.
Inductive failure := KeyFailure | WrongCall | AllocationFailure.
Inductive event :=
| Call (func : nat) (args : list nat)
| DropTarget (func : nat) (err : option failure)
| DropAnswer (obj : nat) (err : option failure)
| DropResident (obj : nat) (err : option failure)
| Reinstalled
| Discard (obj : nat)
| Report (err : failure)
| Clear (err : failure)
| Updated (pair : option (nat * nat))
| DropWrite (obj : nat) (err : option failure)
| Missing (key : nat).

Record world := State {
  mode : scenario;
  changed : bool;
  reinstated : bool;
  discarded : bool;
  history : list event
}.

Definition start s := State s false false false [].
Definition emit w e := State (mode w)
  (match e with Call 6 [3;4] => true | _ => changed w end)
  (match e with Reinstalled => true | _ => reinstated w end)
  (match e with Discard _ => true | _ => discarded w end) (history w ++ [e]).

Definition item := ObjectRecord 1 Ordinary ∅ [].
Definition other := ObjectRecord 0 Ordinary ∅ [].
Definition cls := ObjectRecord 0 (ClassBases []) {[hash_name := 5; comparison_name Equal := 6]} [].
Definition objects : object_heap nat :=
  <[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]>
  (<[1 := Some cls]> (<[3 := Some item]> (<[4 := Some item]>
     (gset_to_gmap (Some other) ({[2;5;6;7;8;9;10;11;12;13]} : gset nat))))).
Definition attrs : attribute_model world nat unit failure := {|
  graph := λ _, objects;
  ancestors := λ _ _, [];
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition answer s (f : nat) (args : list nat) : api_result nat failure :=
  match f,args with
  | 5,[4] => match s with HashFailure => Raised KeyFailure | _ => Returned 7 end
  | 6,[3;4] => match s with EqualityFailure => Raised KeyFailure | _ => Returned 8 end
  | _,_ => Raised WrongCall
  end.
Definition methods : method_model world nat unit failure := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after, out = answer (mode w) f args /\ after = emit w (Call f args);
  drop_target := λ t err w after, after = emit w (DropTarget (method_function t) err)
|}.

Definition hash_checks : hash_validation world nat failure := {|
  hash_payload := λ _ x, match x with 7 => Some 2%Z | _ => None end;
  cast_failure := λ _ w e after, e = WrongCall /\ after = w;
  clear_cast := λ _ w after, after = w;
  hash_type_error := λ w e after, e = WrongCall /\ after = w;
  release_hash := λ v err w after, after = emit w (DropAnswer v err)
|}.
Definition hashing : hash_profile world nat unit unit failure (2^63-1) := {|
  limits := domain64;
  validation := hash_checks;
  hash_methods := methods;
  none_object := 11;
  unhashable := λ _ _ w e after, e = WrongCall /\ after = w;
  hash_lookup := λ _ _, Some PythonHash;
  type_ready := λ _ _, true;
  prepare_type := λ _, succeed tt;
  native_hash := λ _ _ _ _ _, False
|}.
Definition policy : comparison_protocol world nat failure := {|
  has_comparison := λ _ _, true;
  boolean_object := λ b, if b then 8 else 9;
  declined_object := 10;
  text_view := λ _ _, None;
  check_depth := succeed tt;
  clear_lookup_error := λ _ w after, after = w;
  release_comparison := λ v err w after, after = emit w (DropAnswer v err);
  unsupported_order := λ _ _ _ w e after, e = WrongCall /\ after = w;
  result_truth := λ v, succeed (Nat.eqb v 8)
|}.
Definition comparisons := method_comparisons methods policy.
Definition h := callback_hash domain64 2.
Definition call_hash s := emit (start s) (Call 5 [4]).
Definition return_hash s := emit (call_hash s) (DropTarget 5 (pending (answer s 5 [4]))).
Definition hashed s := emit (return_hash s) (DropAnswer 7 None).
Definition call_equal w := emit w (Call 6 [3;4]).
Definition return_equal w := emit (call_equal w) (DropTarget 6 (pending (answer (mode w) 6 [3;4]))).
Definition compared w := emit (return_equal w) (DropAnswer 8 None).
Definition hash_again w :=
  emit (emit (emit w (Call 5 [4])) (DropTarget 5 None)) (DropAnswer 7 None).
Definition release_resident resident err w :=
  let dropped := emit w (DropResident resident err) in
  match mode w,resident,err with
  | Reinsert,3,None => emit (hash_again dropped) Reinstalled
  | _,_,_ => dropped
  end.
Definition reviewed w := release_resident 3 None (compared w).

Lemma run_hash s :
  effect_at (probe_hash hashing 4) (start s) (answer s 5 [4]) (return_hash s).
Proof.
  apply (called_target hashing 4 5 (Target 5 (Some 4)) _ (start s) _ (call_hash s));
    [done|by intros|done|by intros|by intros].
Qed.

Lemma hash_success s :
  s ≠ HashFailure -> effect_at (hash_call hashing 4) (start s) (Returned h) (hashed s).
Proof.
  intros Hmode out after. rewrite (python_slot hashing 4 (start s) out after ltac:(done)).
  have Hraw := run_hash s.
  have Hanswer : answer s 5 [4] = Returned 7 by destruct s.
  rewrite Hanswer in Hraw.
  rewrite /python_hash (chain_at _ _ _ _ _ Hraw).
  by rewrite (finish_fits domain64 hash_checks 7 2 _ _ _ ltac:(done) ltac:(split; compute; easy)).
Qed.

Lemma hash_failure :
  effect_at (hash_call hashing 4) (start HashFailure) (Raised KeyFailure) (return_hash HashFailure).
Proof.
  intros out after. rewrite (python_slot hashing 4 (start HashFailure) out after ltac:(done)).
  apply chain_error_at. exact (run_hash HashFailure).
Qed.


Lemma run_equal w :
  effect_at (cleanup (drop_target methods) (Target 6 (Some 3))
      (invoke_target methods [4] (Target 6 (Some 3)))) w
    (answer (mode w) 6 [3;4]) (return_equal w).
Proof. apply (cleanup_at _ _ _ _ _ (call_equal w)); by intros. Qed.

Lemma equality_success w :
  mode w ≠ EqualityFailure -> effect_at (compare_bool comparisons Equal 3 4) w (Returned true) (compared w).
Proof.
  intros Hmode. apply (interpreted_at comparisons Equal 3 4 w w 8 (return_equal w)); [done|by intros| |].
  - intros out last.
    change (method_attempt methods policy Equal 3 4 w out last <->
      out = Returned (Some 8) /\ last = return_equal w).
    rewrite (direct_comparison methods policy Equal 3 4 w 6 (Target 6 (Some 3)) _ _ ltac:(done) ltac:(done)).
    have Hraw := run_equal w.
    have Hanswer : answer (mode w) 6 [3;4] = Returned 8 by destruct (mode w).
    rewrite Hanswer in Hraw. by rewrite /compare_target (chain_at _ _ _ _ _ Hraw).
  - apply (cleanup_at _ _ _ _ _ (return_equal w)); by intros.
Qed.

Lemma equality_failure w :
  mode w = EqualityFailure ->
  effect_at (compare_bool comparisons Equal 3 4) w (Raised KeyFailure) (return_equal w).
Proof.
  intros Hmode. apply (interpreted_failure comparisons Equal 3 4 w w); [done|by intros|].
  intros out last.
  change (method_attempt methods policy Equal 3 4 w out last <->
    out = Raised KeyFailure /\ last = return_equal w).
  rewrite (direct_comparison methods policy Equal 3 4 w 6 (Target 6 (Some 3)) _ _ ltac:(done) ltac:(done)).
  have Hraw := run_equal w.
  rewrite Hmode in Hraw. apply chain_error_at. exact Hraw.
Qed.


(* Deleting the resident during __eq__ can make its release run a
   finalizer. In this trace the finalizer inserts the query itself.
   Its own hash call is separate from the saved hash of the lookup. *)
Lemma repeated_hash w :
  mode w ≠ HashFailure -> effect_at (hash_call hashing 4) w (Returned h) (hash_again w).
Proof.
  intros Hmode out after. rewrite (python_slot hashing 4 w out after ltac:(done)).
  set returned := emit (emit w (Call 5 [4])) (DropTarget 5 None).
  have Hraw : effect_at (probe_hash hashing 4) w (Returned 7) returned.
  { apply (called_target hashing 4 5 (Target 5 (Some 4)) _ w _ (emit w (Call 5 [4])));
      [done|by intros|done| |by intros].
    intros raw mid. change (raw = answer (mode w) 5 [4] /\ mid = emit w (Call 5 [4]) <->
      raw = Returned 7 /\ mid = emit w (Call 5 [4])). by destruct (mode w). }
  rewrite /python_hash (chain_at _ _ _ _ _ Hraw).
  by rewrite (finish_fits domain64 hash_checks 7 2 _ _ _ ltac:(done) ltac:(split; compute; easy)).
Qed.

Lemma nested_hash w :
  mode w = Reinsert -> effect_at (hash_call hashing 4) w (Returned h) (hash_again w).
Proof. intros Hmode. apply repeated_hash. congruence. Qed.

Lemma finalizer_trace w after :
  mode w = Reinsert ->
  release_resident 3 None w = after <->
    exists mid, hash_call hashing 4 (emit w (DropResident 3 None)) (Returned h) mid /\
      emit mid Reinstalled = after.
Proof.
  intros Hmode. have Hnested := nested_hash (emit w (DropResident 3 None)) Hmode.
  rewrite /release_resident Hmode. split.
  - intros Hafter. exists (hash_again (emit w (DropResident 3 None))). split; last done. by apply Hnested.
  - intros (mid & Hrun & Hafter). by apply Hnested in Hrun as [_ ->].
Qed.

Definition value kind (v : nat) := match kind with Dictionary => v | SetTable => 3 end.
Definition occupied kind stamp size v :=
  HashTable stamp size (λ n, if Z.eqb n 2 then Occupied 0 else EmptyBucket)
    (λ i, match i with
      | 0 => Some (HashEntry 3 2%Z (Some (value kind v)))
      | _ => None
      end).
Definition replacement kind := match kind with Dictionary => 13 | SetTable => 4 end.
Definition reinserted kind : hash_table nat :=
  let slot := match kind with Dictionary => 1 | SetTable => 0 end in
  HashTable 0 8 (λ n, if Z.eqb n 2 then Occupied slot else EmptyBucket)
    (λ i, if Nat.eqb i slot then Some (HashEntry 4 2%Z (Some (replacement kind))) else None).
Definition deleted : hash_table nat :=
  HashTable 0 8 (λ n, if Z.eqb n 2 then DeletedBucket else EmptyBucket) (λ _, None).

(* A resize changes the allocation token while leaving the original
   entry in place. A deletion leaves a tombstone in the same table. *)
Definition compared_table kind w :=
  if discarded w then deleted else match changed w, mode w with
  | true, ReplaceValue => occupied kind 0 8 13
  | true, Resize => occupied kind 1 32 12
  | true, Reinsert => if reinstated w then reinserted kind else deleted
  | true, RemoveEntry | true, EqualityFailure => deleted
  | _, _ => occupied kind 0 8 12
  end.

(* A write trace can subsequently replace the value, delete the row
   or append the query after a deletion. The allocation identity and
   capacity survive these edits. Earlier events remain observable. *)
Definition last_update w := fold_left
  (λ row e, match e with Updated new => Some new | _ => row end) (history w) None.
Definition edited (t : hash_table nat) (pair : option (nat * nat)) : hash_table nat :=
  match pair with
  | Some (k,v) =>
      let i := if Nat.eqb k 3 then 0 else 1 in
      HashTable (token t) (capacity t) (λ n, if Z.eqb n 2 then Occupied i else EmptyBucket)
        (λ j, if Nat.eqb i j then Some (HashEntry k 2%Z (Some v)) else None)
  | None => HashTable (token t) (capacity t)
        (λ n, if Z.eqb n 2 then DeletedBucket else EmptyBucket) (λ _, None)
  end.

Definition current_table kind w (_ : nat) :=
  let original := compared_table kind w in
  match last_update w,kind with
  | Some kv,Dictionary => edited original kv
  | _,_ => original
  end.

Definition probes : probe_protocol world nat perturb_cursor failure (2^63-1) := {|
  order := cpython_order (2^63-1);
  contents := current_table;
  compute_hash := hash_call hashing;
  comparison := comparisons;
  local_equal := λ _ _ _ _, None;
  release_key := λ resident err w after, after = release_resident resident err w
|}.

Definition data : table_model world nat failure := {|
  table_family := λ _ _ x, x = 2;
  mutable_set := λ _ x, x = 2;
  find_key := λ _ _ _ _ _ _, False;
  remove_key := λ _ stored w after, after = emit w (Discard stored);
  add_key := λ _ _ _ _ _, False;
  empty_set := λ _ _ _, False;
  pop_key := λ _ _ _ _, False
|}.
Definition is_key_error e := match e with KeyFailure => true | _ => false end.
Definition report e w after := after = emit w (Report e).
Definition clear e w after := after = emit w (Clear e).
Definition tables := probed_tables probes data.
Definition dictionary := probed_dictionary probes data is_key_error report clear.
Definition origin := Perturb 2 2 0.
Definition failure_world := emit (return_equal (hashed EqualityFailure)) (DropResident 3 (Some KeyFailure)).

Section Lookup.
  Variable kind : table_kind.
  Local Notation lookup := (table_lookup probes kind 2 4).
  Local Notation step := (probe_step probes kind 2 4 h origin).
  Local Notation hit v := (Some (3,value kind v)).

  Lemma first_compared s :
    s ≠ EqualityFailure ->
    effect_at step (hashed s)
      (Returned (resume probes kind 2 h origin 0 0 3 true (reviewed (hashed s))))
      (reviewed (hashed s)).
  Proof.
    intros Hmode. apply (compared_at _ _ _ _ _ _ _ _ _ _ _ (compared (hashed s))).
    - by destruct kind.
    - apply equality_success. done.
    - by intros.
  Qed.

  Lemma replace_value :
    effect_at lookup (start ReplaceValue) (Returned (hit 13)) (reviewed (hashed ReplaceValue)).
  Proof.
    apply (chain_success_at _ _ h _ (hashed ReplaceValue)); first by apply hash_success.
    intros out after.
    have Hstep := first_compared ReplaceValue ltac:(done).
    change (probe probes kind 2 4 h origin (hashed ReplaceValue) out after <->
      out = Returned (hit 13) /\ after = reviewed (hashed ReplaceValue)).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstep). by destruct kind.
  Qed.

  Lemma remove_entry :
    effect_at lookup (start RemoveEntry) (Returned None) (reviewed (hashed RemoveEntry)).
  Proof.
    apply (chain_success_at _ _ h _ (hashed RemoveEntry)); first by apply hash_success.
    set final := reviewed (hashed RemoveEntry).
    have Hstep := first_compared RemoveEntry ltac:(done).
    have Hskip : effect_at step final (Returned (inl (Perturb 3 0 0))) final.
    { apply immediate_at. by destruct kind. }
    have Hstop : effect_at (probe_step probes kind 2 4 h (Perturb 3 0 0)) final (Returned (inr None)) final.
    { apply immediate_at. done. }
    intros out after.
    change (probe probes kind 2 4 h origin (hashed RemoveEntry) out after <->
      out = Returned None /\ after = final).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstep).
    change (probe probes kind 2 4 h origin final out after <-> out = Returned None /\ after = final).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hskip) /finish_probe.
    by rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstop).
  Qed.

  Lemma resize_table :
    effect_at lookup (start Resize) (Returned (hit 12)) (reviewed (reviewed (hashed Resize))).
  Proof.
    apply (chain_success_at _ _ h _ (hashed Resize)); first by apply hash_success.
    set second := reviewed (hashed Resize).
    have Hstep := first_compared Resize ltac:(done).
    have Hnext : effect_at step second
      (Returned (resume probes kind 2 h origin 1 0 3 true (reviewed second))) (reviewed second).
    { apply (compared_at _ _ _ _ _ _ _ _ _ _ _ (compared second)).
      - by destruct kind.
      - apply equality_success. done.
      - by intros. }
    intros out after.
    change (probe probes kind 2 4 h origin (hashed Resize) out after <->
      out = Returned (hit 12) /\ after = reviewed second).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstep).
    change (probe probes kind 2 4 h origin second out after <->
      out = Returned (hit 12) /\ after = reviewed second).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hnext). by destruct kind.
  Qed.

  Lemma finalizer_reinserts :
    effect_at lookup (start Reinsert) (Returned (Some (4,replacement kind))) (reviewed (hashed Reinsert)).
  Proof.
    apply (chain_success_at _ _ h _ (hashed Reinsert)); first by apply hash_success.
    set last := reviewed (hashed Reinsert).
    have Hstep := first_compared Reinsert ltac:(done).
    have Hnext : effect_at step last (Returned (inr (Some (4,replacement kind)))) last.
    { apply immediate_at. by destruct kind. }
    intros out after.
    change (probe probes kind 2 4 h origin (hashed Reinsert) out after <->
      out = Returned (Some (4,replacement kind)) /\ after = last).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstep).
    have Hrestart : resume probes kind 2 h origin 0 0 3 true last = inl origin by destruct kind.
    rewrite Hrestart /finish_probe. by rewrite (probe_at _ _ _ _ _ _ _ _ _ Hnext).
  Qed.

  Lemma failed_known :
    effect_at (known_hash probes kind 2 4 h) (hashed EqualityFailure)
      (Raised KeyFailure) failure_world.
  Proof.
    have Herror : effect_at step (hashed EqualityFailure) (Raised KeyFailure) failure_world.
    { apply (comparison_failed _ _ _ _ _ _ _ 0 0 3 _ (return_equal (hashed EqualityFailure))).
      - by destruct kind.
      - by apply equality_failure.
      - by intros. }
    intros out after. by rewrite /known_hash (probe_at _ _ _ _ _ _ _ _ _ Herror).
  Qed.

  Lemma failed_comparison :
    effect_at lookup (start EqualityFailure) (Raised KeyFailure) failure_world.
  Proof.
    apply (chain_success_at _ _ h _ (hashed EqualityFailure)); first by apply hash_success.
    apply failed_known.
  Qed.

  Lemma failed_hash :
    effect_at lookup (start HashFailure) (Raised KeyFailure) (return_hash HashFailure).
  Proof. apply chain_error_at. exact hash_failure. Qed.

  Definition expected s : api_result (option (nat * nat)) failure :=
    match s with
    | ReplaceValue => Returned (hit 13)
    | Resize => Returned (hit 12)
    | Reinsert => Returned (Some (4,replacement kind))
    | RemoveEntry => Returned None
    | _ => Raised KeyFailure
    end.

  Definition final s := match s with
    | ReplaceValue | RemoveEntry | Reinsert => reviewed (hashed s)
    | Resize => reviewed (reviewed (hashed s))
    | EqualityFailure => failure_world
    | HashFailure => return_hash HashFailure
    end.

  Lemma all_probes s : effect_at lookup (start s) (expected s) (final s).
  Proof.
    destruct s; [apply replace_value|apply remove_entry|apply resize_table|apply failed_hash|apply failed_comparison|apply finalizer_reinserts].
  Qed.
End Lookup.


Definition advertised kind (project : nat * nat -> nat) s :=
  match expected kind s with
  | Returned item => Returned (option_map project item)
  | Raised e => Raised e
  end.

Lemma published kind project s :
  effect_at (projected_lookup probes kind project 2 4) (start s)
    (advertised kind project s) (final s).
Proof.
  have Hprobe := all_probes kind s. rewrite /advertised.
  destruct (expected kind s) as [hit|e].
  - by apply projected_at.
  - by apply chain_error_at.
Qed.

Lemma dictionary_value s :
  effect_at (lookup_value dictionary 2 4) (start s) (advertised Dictionary snd s) (final s).
Proof. exact (published Dictionary snd s). Qed.

Definition member_result (s : scenario) : api_result bool failure :=
  match s with
  | ReplaceValue | Resize | Reinsert => Returned true
  | RemoveEntry => Returned false
  | _ => Raised KeyFailure
  end.

Lemma membership kind s :
  effect_at (key_call tables (ContainsKey kind) 2 4) (start s) (member_result s) (final s).
Proof.
  intros out after. rewrite contains_exact.
  have Hresident := published kind fst s.
  destruct s; try (apply chain_error_at; exact Hresident).
  - apply (chain_success_at _ _ (Some 3) _ (final ReplaceValue)); [exact Hresident|by intros].
  - apply (chain_success_at _ _ None _ (final RemoveEntry)); [exact Hresident|by intros].
  - apply (chain_success_at _ _ (Some 3) _ (final Resize)); [exact Hresident|by intros].
  - apply (chain_success_at _ _ (Some 4) _ (final Reinsert)); [exact Hresident|by intros].
Qed.

Definition after_discard s :=
  match s with ReplaceValue | Resize => emit (final s) (Discard 3)
    | Reinsert => emit (final s) (Discard 4) | _ => final s end.

Lemma discard s :
  effect_at (key_call tables DiscardKey 2 4) (start s) (member_result s) (after_discard s).
Proof.
  intros out after. rewrite discard_exact.
  have Hresident := published SetTable fst s.
  destruct s; try (apply chain_error_at; exact Hresident).
  - apply (chain_success_at _ _ (Some 3) _ (final ReplaceValue)); [exact Hresident|by intros].
  - apply (chain_success_at _ _ None _ (final RemoveEntry)); [exact Hresident|by intros].
  - apply (chain_success_at _ _ (Some 3) _ (final Resize)); [exact Hresident|by intros].
  - apply (chain_success_at _ _ (Some 4) _ (final Reinsert)); [exact Hresident|by intros].
Qed.

Lemma discarded_resident s :
  member_result s = Returned true ->
  (exists key, after_discard s = emit (final s) (Discard key)) /\
    forall kv, ~ active_pair (current_table SetTable (after_discard s) 2) kv.
Proof.
  destruct s; try discriminate; intros _; split.
  - by exists 3.
  - intros kv (i & r & He & _). discriminate.
  - by exists 3.
  - intros kv (i & r & He & _). discriminate.
  - by exists 4.
  - intros kv (i & r & He & _). discriminate.
Qed.

Definition legacy := legacy_get probes is_key_error report clear.

Lemma legacy_hash :
  effect_at (legacy 2 4) (start HashFailure) (Returned None)
    (emit (return_hash HashFailure) (Report KeyFailure)).
Proof.
  intros out after.
  exact (report_hash_error probes is_key_error report clear 2 4 _ _ _ hash_failure out after).
Qed.

Lemma legacy_equal :
  effect_at (legacy 2 4) (start EqualityFailure) (Returned None)
    (emit failure_world (Clear KeyFailure)).
Proof.
  intros out after.
  exact (clear_comparison_key_error probes is_key_error report clear 2 4 _ _ _ _ _
    (hash_success EqualityFailure ltac:(done)) (failed_known Dictionary) eq_refl out after).
Qed.


(* A separate profile replaces the backing table on every comparison.
   Its allocation count increases even though the resident is unchanged. *)
Definition replaces e := match e with Call 6 [3;4] => 1 | _ => 0 end.
Fixpoint replacements (events : list event) : nat :=
  match events with
  | [] => 0
  | e :: rest => replaces e + replacements rest
  end.

Lemma replacements_app events more :
  replacements (events ++ more) = replacements events + replacements more.
Proof.
  induction events as [|e rest IH]; first done.
  simpl. lia.
Qed.

Definition repeated : probe_protocol world nat perturb_cursor failure (2^63-1) := {|
  order := order probes;
  contents := λ kind w _, occupied kind (replacements (history w)) 8 12;
  compute_hash := compute_hash probes;
  comparison := comparison probes;
  local_equal := local_equal probes;
  release_key := release_key probes
|}.

Lemma reallocated w :
  mode w = Resize ->
  replacements (history (reviewed w)) = S (replacements (history w)).
Proof.
  intros Hmode. rewrite /reviewed /release_resident /compared /return_equal /call_equal /emit /= Hmode /=.
  rewrite !replacements_app /=. lia.
Qed.

Lemma repeated_restart kind w :
  mode w = Resize -> effect_at (probe_step repeated kind 2 4 h origin)
    w (Returned (inl origin)) (reviewed w).
Proof.
  intros Hmode.
  have Hplan : plan repeated kind 2 4 h origin w =
    CompareResident (replacements (history w)) 0 3 by destruct kind.
  have Hstale : resume repeated kind 2 h origin (replacements (history w)) 0 3 true
    (reviewed w) = inl origin.
  { rewrite /resume /current_entry.
    have Hdiff : token (contents repeated kind (reviewed w) 2) ≠ replacements (history w).
    { change (replacements (history (reviewed w)) ≠ replacements (history w)).
      rewrite (reallocated w Hmode). lia. }
    by rewrite (proj2 (Nat.eqb_neq _ _) Hdiff). }
  rewrite -Hstale. apply (compared_at _ _ _ _ _ _ _ _ _ _ _ (compared w)).
  - exact Hplan.
  - apply equality_success. congruence.
  - by intros.
Qed.

Lemma no_retry_bound kind out after :
  ~ table_lookup repeated kind 2 4 (start Resize) out after.
Proof.
  rewrite /table_lookup (chain_at _ _ h _ (hashed Resize) (hash_success Resize ltac:(done))).
  apply (no_completion repeated kind 2 4 h (λ pos w, pos = origin /\ mode w = Resize)); last done.
  intros pos w r last [-> Hmode] Hstep. apply (repeated_restart _ _ Hmode) in Hstep as [-> ->].
  exists origin. split; first done. split; first done.
  by rewrite /reviewed /release_resident /compared /return_equal /call_equal /emit /= Hmode.
Qed.
