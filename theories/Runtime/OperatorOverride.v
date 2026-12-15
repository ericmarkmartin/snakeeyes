From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace
  Operators OperatorSlots OperatorPhase Calls Comparison Lookup Methods MethodComparison
  MethodOverload MethodArithmetic ArithmeticSlots.
Require SnakeEyes.Runtime.ReflectedComparison.

(* 3 and 4 are instances of classes 0 and 1. Their reflected methods
   are descriptors 5 and 6 of class 2. Comparing those descriptors
   installs function 8 on the subclass. Method 9 would return the
   left operand. Calling the stale method raises an error. *)
Inductive override_event :=
| ReadClass (cls : nat)
| Execute (f : nat) (args : list nat)
| TestBoolean (obj : nat)
| ReleaseObject (obj : nat) (err : option unit).

Record override_world := OverrideWorld {
  replaced : bool;
  history : list override_event
}.

Definition initial_override := OverrideWorld false [].
Definition record_event w event := OverrideWorld (replaced w) (history w ++ [event]).
Definition execute_method w f args :=
  OverrideWorld (replaced w || Nat.eqb f 7) (history w ++ [Execute f args]).
Definition forward_add := numeric_name (Arithmetic Add) ForwardMethod.
Definition reverse_add := numeric_name (Arithmetic Add) ReverseMethod.
Definition operand (cls : nat) := ObjectRecord cls Objects.Ordinary ∅ [].
Definition base_type := ObjectRecord 14 (ClassBases []) {[forward_add := 9; reverse_add := 5]} [].
Definition derived_type w := ObjectRecord 14 (ClassBases [0])
  {[reverse_add := if replaced w then 8 else 6]} [].
Definition descriptor_type := ObjectRecord 14 (ClassBases []) {[comparison_name Unequal := 7]} [].
Definition override_graph w : object_heap nat :=
  <[0 := Some base_type]> (<[1 := Some (derived_type w)]> (<[2 := Some descriptor_type]>
  (<[3 := Some (operand 0)]> (<[4 := Some (operand 1)]> (<[5 := Some (operand 2)]>
  (<[6 := Some (operand 2)]> (<[14 := Some (ObjectRecord 14 (ClassBases []) ∅ [])]>
  (gset_to_gmap (Some (operand 14)) ({[7;8;9;10;11;12;13]} : gset nat))))))))).

Definition override_attrs : attribute_model override_world nat unit unit := {|
  graph := override_graph;
  ancestors := λ _ cls, if Nat.eqb cls 1 then [0] else [];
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

Definition override_result (f : nat) : api_result nat unit :=
  match f with 7 => Returned 11 | 8 => Returned 4 | 9 => Returned 3 | _ => Raised tt end.
Definition release_override obj err w after := after = record_event w (ReleaseObject obj err).
Definition override_methods : method_model override_world nat unit unit := {|
  method_attrs := override_attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after,
    out = override_result f /\ after = execute_method w f args;
  drop_target := λ t, release_override (method_function t)
|}.

Definition override_results : comparison_protocol override_world nat unit := {|
  has_comparison := λ _ _, true;
  boolean_object := λ b, if b then 11 else 12;
  declined_object := 10;
  text_view := λ _ _, None;
  check_depth := succeed tt;
  clear_lookup_error := λ _ w after, after = w;
  release_comparison := release_override;
  unsupported_order := λ _ _ _ w _ after, after = w;
  result_truth := λ obj w out after,
    out = Returned (Nat.eqb obj 11) /\ after = record_event w (TestBoolean obj)
|}.

Definition override_lookups : lookup_model override_world nat unit := {|
  get := λ _ cls _ w out after, exists d,
    field_at (override_graph w) cls reverse_add = Some d /\
    out = Returned d /\ after = record_event w (ReadClass cls);
  direct_lookup := λ _ _ _, None;
  is_missing := λ _ _, false;
  clear_missing := λ _ w after, after = w;
  discard_value := λ obj, release_override obj None;
  report := λ _ w after, after = w
|}.
Definition override_comparisons := method_comparisons override_methods override_results.
Definition override_checks : overload_model override_world nat unit := {|
  read_class_operator := class_operator override_attrs override_lookups (λ _, 13);
  method_comparison := override_comparisons;
  release_method := release_override
|}.

Definition override_slots : arithmetic_slots override_world nat unit unit := {|
  numeric_types := graph_types override_attrs;
  ordinary_handler := λ request _ obj, match request, obj with
    | Binary Add Ordinary, 3 | Binary Add Ordinary, 4 => Some tt
    | _, _ => None end;
  inplace_handler := λ _ _ _, None;
  call_numeric := λ _ _ _ _ _ _ _, False;
  sequence_table := λ _ _, None;
  call_concat := λ _ _ _ _ _ _, False;
  repeat_count := λ _ _ _ _, False;
  call_repeat := λ _ _ _ _ _ _, False;
  binary_error := λ _ _ _ w _ after, after = w
|}.
Definition empty_powers : power_slots override_world nat unit unit := {|
  power_types := graph_types override_attrs;
  power_handler := λ _ _, None;
  inplace_power_handler := λ _ _, None;
  call_power := λ _ _ _ _ _ _ _, False;
  power_error := λ _ _ _ w _ after, after = w
|}.
Definition override_wrapper (_ : unit) := Some Ordinary.
Definition override_protocol :=
  installed_protocol override_methods override_slots empty_powers override_wrapper
    override_checks override_results (λ _ _ w _ after, after = w).
Definition override_operators :=
  method_operators override_methods override_protocol override_wrapper override_slots.

Definition class_reads := OverrideWorld false [ReadClass 1;ReadClass 0].
Definition compared := OverrideWorld true
  [ReadClass 1;ReadClass 0;Execute 7 [5;6];ReleaseObject 7 None].
Definition distinguished := record_event (record_event compared (TestBoolean 11)) (ReleaseObject 11 None).
Definition checked := record_event (record_event distinguished (ReleaseObject 5 None))
  (ReleaseObject 6 None).
Definition override_final := record_event (execute_method checked 8 [4;3]) (ReleaseObject 8 None).

Lemma override_selected :
  numeric_order override_protocol (Arithmetic Add) 3 4 initial_override = CheckOverride /\
  find_special override_attrs reverse_add initial_override 4 = Some 6 /\
  find_special override_attrs reverse_add checked 4 = Some 8.
Proof. repeat split; reflexivity. Qed.

Lemma override_read x cls d w :
  object_at (override_graph w) x (operand cls) ->
  field_at (override_graph w) cls reverse_add = Some d ->
  effect_at (read_class_operator override_checks reverse_add x) w
    (Returned (Some d)) (record_event w (ReadClass cls)).
Proof.
  intros Hobj Hfield out after.
  change (class_operator override_attrs override_lookups (λ _, 13) reverse_add x w out after <-> out = Returned (Some d) /\ after = record_event w (ReadClass cls)).
  rewrite (class_operator_exact override_attrs _ _ _ _ _ _ _ _ Hobj).
  change (via_slot override_lookups Attribute cls 13 w out after <-> out = Returned (Some d) /\ after = record_event w (ReadClass cls)).
  split.
  - intros Hread. destruct Hread as [v mid Hget|e first mid Hget|e mid Hget];
      destruct Hget as (obj & Hattr & Heq & ->); try discriminate.
    rewrite Hfield in Hattr. injection Hattr as <-. by injection Heq as ->.
  - intros [-> ->]. apply Found. by exists d.
Qed.

Lemma override_inequality :
  effect_at (method_attempt override_methods override_results Unequal 5 6)
    class_reads (Returned (Some 11)) compared.
Proof.
  intros out after.
  have Hlookup : lookup_comparison override_methods override_results Unequal class_reads 5 =
    ComparisonDescriptor 7 by done.
  have Htarget : direct_target override_methods 7 5 class_reads = Some (Target 7 (Some 5)) by done.
  rewrite (direct_comparison _ _ _ _ _ _ _ _ _ _ Hlookup Htarget).
  apply (chain_success_at _ _ 11 _ compared).
  - apply (cleanup_at _ _ _ _ _ (execute_method class_reads 7 [5;6])); by intros.
  - by intros.
Qed.

Lemma override_truth :
  effect_at (compare_bool override_comparisons Unequal 5 6)
    class_reads (Returned true) distinguished.
Proof.
  have Hcompare : effect_at (compare_call override_comparisons Unequal 5 6)
    class_reads (Returned 11) compared.
  { intros out after. rewrite compare_call_effect.
    apply (chain_success_at _ _ tt _ class_reads); first by intros.
    intros r next.
    change (phase (attempt override_comparisons Unequal 5 6) [false;true]
      class_reads (Calls.fallback override_comparisons Unequal 5 6) r next <->
      r = Returned 11 /\ next = compared).
    apply (ReflectedComparison.phase_known_attempt _ _ _ _ _ _ _
      (Returned (Some 11)) compared). exact override_inequality. }
  intros out after. rewrite compare_bool_effect.
  change (chain (compare_call override_comparisons Unequal 5 6)
    (truth_and_release override_comparisons) class_reads out after <->
    out = Returned true /\ after = distinguished).
  rewrite (chain_at _ _ _ _ _ Hcompare).
  apply (cleanup_at _ _ _ _ _ (record_event compared (TestBoolean 11))); by intros.
Qed.

Lemma override_checked :
  effect_at (overloaded override_checks reverse_add 3 4)
    initial_override (Returned true) checked.
Proof.
  apply (chain_success_at _ _ (Some 6) _ (record_event initial_override (ReadClass 1))).
  - apply (override_read 4 1); done.
  - apply (cleanup_at _ _ _ _ _ (record_event distinguished (ReleaseObject 5 None))).
    + apply (chain_success_at _ _ (Some 5) _ class_reads).
      * apply (override_read 3 0); done.
      * apply (cleanup_at _ _ _ _ _ distinguished); [exact override_truth|by intros].
    + by intros.
Qed.

Lemma override_replacement :
  effect_at (maybe_numeric override_methods override_protocol reverse_add 4 3)
    checked (Returned 4) override_final.
Proof.
  destruct override_selected as (_ & _ & Hnew).
  intros out after. rewrite /maybe_numeric /invoke_or.
  change (find_special (method_attrs override_methods) reverse_add checked 4 = Some 8) in Hnew.
  rewrite Hnew.
  have Htarget : direct_target override_methods 8 4 checked = Some (Target 8 (Some 4)) by done.
  rewrite (direct_call _ _ _ _ _ _ _ _ Htarget).
  apply (cleanup_at _ _ _ _ _ (execute_method checked 8 [4;3])); by intros.
Qed.

Lemma override_attempt :
  effect_at (arithmetic_attempt override_methods override_protocol (Arithmetic Add) 3 4)
    initial_override (Returned (Some 4)) override_final.
Proof.
  apply (chain_success_at _ _ 4 _ override_final); last by intros.
  intros out after. rewrite /shared_call (proj1 override_selected).
  apply (chain_success_at _ _ true _ checked); first exact override_checked.
  apply (chain_success_at _ _ 4 _ override_final); first exact override_replacement.
  by intros.
Qed.

(* The generated add client can conclude that the result aliases the
   right operand. This includes the full order and release trace. *)
Lemma override_add :
  effect_at (binary_call override_operators (Binary Add Ordinary) 3 4)
    initial_override (Returned 4) override_final.
Proof.
  intros out after. rewrite /binary_call phase_empty.
  rewrite (shared_ordinary override_methods override_protocol override_wrapper override_slots
    (Binary Add Ordinary) 3 4 initial_override tt out after (eq_refl _) (eq_refl _) (eq_refl _)).
  split.
  - intros [(v & -> & Hvalue)|[(e & -> & Herror)|(mid & Hnone & _)]].
    + apply override_attempt in Hvalue as [Heq ->]. by injection Heq as ->.
    + apply override_attempt in Herror as [Heq _]. discriminate.
    + apply override_attempt in Hnone as [Heq _]. discriminate.
  - intros [-> ->]. left. exists 4. split; first done. by apply override_attempt.
Qed.
