From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Methods Lookup
  Calls TypeChecks MethodCheck.

(* The receiver 7 is tested against (5, (6, 13)). Metaclass 3 of
   target 5 has descriptor 10. Its checker installs descriptor 12
   on metaclass 4 of target 6, hiding an inherited stale descriptor.
   The target dictionaries also contain stale attributes. *)
Inductive check_failure := BindingFailure | EntryFailure | CallFailure | TruthFailure | Stale.
Inductive check_mode := MatchSecond | FailBinding | FailEntry | FailCall | FailTruth.
Inductive check_event :=
| Enter
| Leave (err : option check_failure)
| Bind (descriptor target : nat)
| Call (checker : nat) (args : list nat)
| Drop (obj : nat) (err : option check_failure)
| Test (obj : nat).

Record check_world := CheckWorld {
  mode : check_mode;
  installed : bool;
  history : list check_event
}.

Definition begin_check mode := CheckWorld mode false [].
Definition emit w event :=
  CheckWorld (mode w) (match event with Call 14 _ => true | _ => installed w end)
    (history w ++ [event]).
Definition key := checker_name InstanceTest.
Definition basic (cls : nat) shape := ObjectRecord cls shape ∅ [].
Definition class_cell cls bases := basic cls (ClassBases bases).
Definition attributed cls bases d := put_attribute (class_cell cls bases) key d.
Definition second_meta w :=
  if installed w then attributed 0 [19] 12 else class_cell 0 [19].
Definition plain := basic 1 Objects.Ordinary.
Definition outer_tuple := basic 2 (TupleItems [5;9]).
Definition inner_tuple := basic 2 (TupleItems [6;13]).

Definition check_graph w : object_heap nat :=
  <[4 := Some (second_meta w)]> (<[0 := Some (class_cell 0 [1])]> (<[1 := Some (class_cell 0 [])]>
  (<[2 := Some (class_cell 0 [1])]> (<[3 := Some (attributed 0 [0] 10)]>
  (<[5 := Some (attributed 3 [1] 11)]> (<[6 := Some (attributed 4 [1] 11)]>
  (<[8 := Some outer_tuple]> (<[9 := Some inner_tuple]> (<[19 := Some (attributed 0 [0] 11)]>
  (gset_to_gmap (Some plain) ({[7;10;11;12;13;14;15;16;17;18]} : gset nat))))))))))).

Lemma check_layout w x d :
  object_at (check_graph w) x d -> class_id d = 0 -> exists bases, kind d = ClassBases bases.
Proof.
  intros Hx. rewrite /object_at /check_graph !lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
  repeat (destruct Hx as [[_ Hrec]|[_ Hx]]; first injection Hrec as <-).
  all: try discriminate; try by intros _; eexists.
  - unfold second_meta. destruct (installed w); intros _; by eexists.
  - destruct Hx as [_ Heq]. injection Heq as <-. discriminate.
Qed.

Definition bind_answer mode d target : api_result nat check_failure :=
  match d, target, mode with
  | 10,5,_ => Returned 14
  | 12,6,FailBinding => Raised BindingFailure
  | 12,6,_ => Returned 15
  | _,_,_ => Raised Stale
  end.

Definition call_answer mode f args : api_result nat check_failure :=
  match f, args, mode with
  | 14,[7],_ => Returned 16
  | 15,[7],FailCall => Raised CallFailure
  | 15,[7],_ => Returned 17
  | _,_,_ => Raised Stale
  end.

Definition truth_answer mode obj : api_result bool check_failure :=
  match obj, mode with
  | 16,_ => Returned false
  | 17,FailTruth => Raised TruthFailure
  | 17,_ => Returned true
  | _,_ => Raised Stale
  end.

Definition guard_answer w : api_result unit check_failure :=
  match mode w, reverse (history w) with
  | FailEntry,Bind 12 6 :: _ => Raised EntryFailure
  | _,_ => Returned tt
  end.

Definition check_attrs : attribute_model check_world nat unit check_failure := {|
  graph := check_graph;
  ancestors := λ _ cls, match cls with
    | 1 => [] | 3 | 19 => [0;1] | 4 => [19;0;1] | _ => [1]
    end;
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d target w out after,
    out = bind_answer (mode w) d target ∧ after = emit w (Bind d target);
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition override_methods : method_model check_world nat unit check_failure := {|
  method_attrs := check_attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ f args w out after,
    out = call_answer (mode w) f args ∧ after = emit w (Call f args);
  drop_target := λ t err w after, after = emit w (Drop (method_function t) err)
|}.

(* Only type testing is used in this example. Other entry points and
   optional class lookup cannot account for the observed behavior. *)
Definition unused_calls : call_model check_world nat check_failure := {|
  tuple_args := λ _ _, False; dict_args := λ _ _, False;
  dispatch := λ _ _, NotCallable; Calls.invoke := λ _ _ _ _ _ _ _, False;
  actual_type := λ _ _, 1; is_type := λ _ _, False;
  flags := λ _ _, 0%Z; subtype := λ _ _ _, false;
  test_type := λ _ _ _ _ _ _, False; type_field_value := λ _ _ _ _ _, False;
  is_text := λ _ _, False
|}.

Definition unused_lookup : lookup_model check_world nat check_failure := {|
  get := λ _ _ _ w out after, out = Raised Stale ∧ after = w;
  direct_lookup := λ _ _ _, None; is_missing := λ _ _, false;
  clear_missing := λ _ w after, after = w; discard_value := λ _ w after, after = w;
  report := λ _ w after, after = w
|}.

Definition override_profile : check_profile check_world nat unit check_failure := {|
  checker_methods := override_methods; ordinary_calls := unused_calls;
  type_object := 0; fallback_type := 1; different_fallback := Nat.neq_succ_0 0;
  type_layout := check_layout; union_members := λ _ _, None;
  attributes_lookup := unused_lookup; class_name_id := 18;
  abstract_class := λ _ _ _ w out after, out = Raised Stale ∧ after = w;
  answer_truth := λ obj w out after,
    out = truth_answer (mode w) obj ∧ after = emit w (Test obj);
  check_release := λ obj err w after, after = emit w (Drop obj err);
  enter_check := λ _ w out after, out = guard_answer w ∧ after = emit w Enter;
  leave_check := λ _ err w after, after = emit w (Leave err)
|}.

Definition override_model := method_check_model override_profile.
Definition entry := check override_model InstanceTest 7.
Definition members := check_list override_model InstanceTest 7.

Definition body_world w checker := emit (emit w Enter) (Call checker [7]).
Definition drop_world w checker err := emit (emit (body_world w checker) (Leave err)) (Drop checker err).
Definition tested_world w checker value err :=
  emit (emit (drop_world w checker None) (Test value)) (Drop value err).

Definition invoke_checker checker := TypeChecks.invoke override_model InstanceTest checker 7.

Lemma refused_entry w checker :
  guard_answer w = Raised EntryFailure ->
  effect_at (invoke_checker checker) w (Raised EntryFailure)
    (emit (emit w Enter) (Drop checker (Some EntryFailure))).
Proof.
  intros Hguard. apply chain_error_at.
  apply (cleanup_at _ _ _ _ _ (emit w Enter)); last by intros.
  apply chain_error_at. intros out after.
  by rewrite -Hguard.
Qed.

Lemma failed_call w checker e :
  guard_answer w = Returned tt -> call_answer (mode w) checker [7] = Raised e ->
  effect_at (invoke_checker checker) w (Raised e) (drop_world w checker (Some e)).
Proof.
  intros Hguard Hcall. apply chain_error_at.
  apply (cleanup_at _ _ _ _ _ (emit (body_world w checker) (Leave (Some e)))); last by intros.
  apply (chain_success_at _ _ tt _ (emit w Enter)).
  - intros out after. by rewrite -Hguard.
  - apply (cleanup_at _ _ _ _ _ (body_world w checker)); last by intros.
    intros out after. by rewrite -Hcall.
Qed.

Lemma checked_answer w checker value :
  guard_answer w = Returned tt -> call_answer (mode w) checker [7] = Returned value ->
  effect_at (invoke_checker checker) w (truth_answer (mode w) value)
    (tested_world w checker value (pending (truth_answer (mode w) value))).
Proof.
  intros Hguard Hcall. apply (chain_success_at _ _ value _ (drop_world w checker None)).
  - apply (cleanup_at _ _ _ _ _ (emit (body_world w checker) (Leave None))); last by intros.
    apply (chain_success_at _ _ tt _ (emit w Enter)).
    + intros out after. by rewrite -Hguard.
    + apply (cleanup_at _ _ _ _ _ (body_world w checker)); last by intros.
      intros out after. by rewrite -Hcall.
  - apply (cleanup_at _ _ _ _ _ (emit (drop_world w checker None) (Test value))); by intros.
Qed.

Lemma override_checker target d w answer next :
  route override_model InstanceTest 7 target w = SpecialCheck ->
  find_checker override_profile InstanceTest w target = Some d ->
  effect_at (chain (descriptor_value check_attrs d target) invoke_checker) w answer next ->
  effect_at (entry target) w answer next.
Proof.
  intros Hroute Hfind Hbody out after.
  rewrite /entry (special_check _ _ _ _ _ _ _ Hroute)
    (special_method override_profile InstanceTest 7 target w out after d Hfind).
  apply Hbody.
Qed.

Definition first_entry mode := emit (begin_check mode) Enter.
Definition first_after mode :=
  tested_world (emit (first_entry mode) (Bind 10 5)) 14 16 None.
Definition second_entry mode := emit (first_after mode) Enter.
Definition second_bound mode := emit (second_entry mode) (Bind 12 6).

Lemma replaced_checker mode :
  field_at (check_graph (first_entry mode)) 6 key = Some 11 /\
  find_checker override_profile InstanceTest (first_entry mode) 6 = Some 11 /\
  field_at (check_graph (second_entry mode)) 6 key = Some 11 /\
  find_checker override_profile InstanceTest (second_entry mode) 6 = Some 12.
Proof. by repeat split. Qed.

Lemma first_checker mode : effect_at (entry 5) (first_entry mode) (Returned false) (first_after mode).
Proof.
  apply (override_checker _ 10); [done|done|].
  apply (chain_success_at _ _ 14 _ (emit (first_entry mode) (Bind 10 5))); first by intros.
  apply (checked_answer (emit (first_entry mode) (Bind 10 5)) 14 16); by destruct mode.
Qed.

Definition final_answer mode : api_result bool check_failure :=
  match mode with
  | MatchSecond => Returned true
  | FailBinding => Raised BindingFailure
  | FailEntry => Raised EntryFailure
  | FailCall => Raised CallFailure
  | FailTruth => Raised TruthFailure
  end.

Definition second_after mode :=
  let bound := second_bound mode in
  match mode with
  | MatchSecond => tested_world bound 15 17 None
  | FailBinding => bound
  | FailEntry => emit (emit bound Enter) (Drop 15 (Some EntryFailure))
  | FailCall => drop_world bound 15 (Some CallFailure)
  | FailTruth => tested_world bound 15 17 (Some TruthFailure)
  end.

Lemma second_checker mode :
  effect_at (entry 6) (second_entry mode) (final_answer mode) (second_after mode).
Proof.
  apply (override_checker _ 12); [done|done|].
  destruct mode.
  - apply (chain_success_at _ _ 15 _ (second_bound MatchSecond)); first by intros.
    by apply (checked_answer (second_bound MatchSecond) 15 17).
  - apply chain_error_at. by intros.
  - apply (chain_success_at _ _ 15 _ (second_bound FailEntry)); first by intros.
    by apply (refused_entry (second_bound FailEntry) 15).
  - apply (chain_success_at _ _ 15 _ (second_bound FailCall)); first by intros.
    by apply (failed_call (second_bound FailCall) 15 CallFailure).
  - apply (chain_success_at _ _ 15 _ (second_bound FailTruth)); first by intros.
    by apply (checked_answer (second_bound FailTruth) 15 17).
Qed.

Lemma entered_group target entries w answer next :
  route override_model InstanceTest 7 target w = Grouped entries ->
  guard_answer w = Returned tt ->
  effect_at (members entries) (emit w Enter) answer next ->
  effect_at (entry target) w answer (emit next (Leave (pending answer))).
Proof.
  intros Hroute Hguard Hmembers out after. rewrite /entry
    (grouped_check override_profile InstanceTest 7 target w out after entries Hroute).
  apply (chain_success_at _ _ tt _ (emit w Enter)); first by intros; rewrite -Hguard.
  apply (cleanup_at _ _ _ _ _ next); [exact Hmembers|by intros].
Qed.

Definition nested_after mode :=
  emit (second_after mode) (Leave (pending (final_answer mode))).
Definition final_world mode :=
  emit (nested_after mode) (Leave (pending (final_answer mode))).

(* The last target 13 is skipped in all five cases. A false first
   answer forwards the modified class dictionary into the inner tuple.
   The exception crosses both group exits on any failing path. *)
Lemma nested_check mode :
  effect_at (entry 9) (first_after mode) (final_answer mode) (nested_after mode).
Proof.
  apply (entered_group _ [6;13]); [done|by destruct mode|].
  apply stop_at; [by destruct mode|apply second_checker].
Qed.

Theorem override_test mode :
  effect_at (test_type (method_calls override_profile) InstanceTest 7 8) (begin_check mode)
    (final_answer mode) (final_world mode).
Proof.
  apply (entered_group _ [5;9]); [done|by destruct mode|].
  apply (more_at _ _ _ _ _ _ (first_after mode)); first apply first_checker.
  apply stop_at; [by destruct mode|apply nested_check].
Qed.
