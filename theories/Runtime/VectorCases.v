From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes Methods
  Calls VectorArguments VectorCall MethodLookup VectorForward.

(* Instances 1 and 2 share class 0 and its method 4. Instance 1 stores
   the same function as an own attribute. Class 3's data descriptor 5
   replaces itself with method 4, and returns 4 as an ordinary value.
   The first and second calls on instance 6 thus use the same callable
   with different receiver handling. Instance 8 also has an own value. *)
Inductive vector_mode := VectorSuccess | GetterRaises | FunctionRaises.
Inductive vector_error := GetterError | FunctionError.
Inductive vector_event :=
| BindAt (x : nat)
| ReleaseDescriptor (err : option vector_error)
| FunctionArgs (a : vector_args nat)
| ReleaseFunction (t : method_target nat) (err : option vector_error).
Record vector_world := VectorWorld {
  changed_method : bool;
  vector_scenario : vector_mode;
  vector_events : list vector_event
}.

Definition before_vector mode := VectorWorld false mode [].
Definition run_name : list Z := [114;117;110]%Z.
Definition vm_class := ObjectRecord 7 (ClassBases []) ∅ [].
Definition vm_obj (c : nat) := ObjectRecord c Objects.Ordinary ∅ [].
Definition vm_shadow c := put_attribute (vm_obj c) run_name 4.
Definition vm_direct := put_attribute vm_class run_name 4.
Definition vm_getter := put_attribute vm_class run_name 5.
Definition vm_keys := ObjectRecord 7 (TupleItems [10]) ∅ [].
Definition vm_common : object_heap nat :=
  <[0 := Some vm_direct]> (<[1 := Some (vm_shadow 0)]> (<[2 := Some (vm_obj 0)]>
  (<[6 := Some (vm_obj 3)]> (<[7 := Some vm_class]> (<[8 := Some (vm_shadow 3)]>
  (<[11 := Some vm_keys]> (gset_to_gmap (Some (vm_obj 7)) ({[4;9;10;12]} : gset nat)))))))).
Definition vm_graph (changed : bool) :=
  <[5 := if changed then None else Some (vm_obj 7)]>
    (<[3 := Some (if changed then vm_direct else vm_getter)]> vm_common).

Definition getter_answer mode : api_result nat vector_error :=
  match mode with GetterRaises => Raised GetterError | _ => Returned 4 end.
Definition after_getter x w := VectorWorld true (vector_scenario w)
  (vector_events w ++ [BindAt x; ReleaseDescriptor (pending (getter_answer (vector_scenario w)))]).
Definition vector_log w event :=
  VectorWorld (changed_method w) (vector_scenario w) (vector_events w ++ [event]).
Definition function_answer mode a :=
  match mode with
  | FunctionRaises => Raised FunctionError
  | _ => match vector_keywords a, vector_positional a with
         | (_,v) :: _, _ => Returned v
         | [], x :: _ => Returned x
         | [], [] => Returned 12
         end
  end.
Definition vector_body (f : nat) a w out after :=
  f = 4 ∧ out = function_answer (vector_scenario w) a ∧ after = vector_log w (FunctionArgs a).
Definition after_function t a w :=
  vector_log (vector_log w (FunctionArgs a))
    (ReleaseFunction t (pending (function_answer (vector_scenario w) a))).

Definition vm_attrs : attribute_model vector_world nat unit vector_error := {|
  graph := λ w, vm_graph (changed_method w);
  ancestors := λ _ _, [];
  descriptor := λ _ d, if Nat.eqb d 5
    then DescriptorSlots (Some tt) (Some tt) else DescriptorSlots None None;
  plain_name := λ _ _ k, if Nat.eqb k 9 then Some run_name else None;
  invoke_get := λ _ d x w out after, d = 5 ∧
    out = getter_answer (vector_scenario w) ∧ after = after_getter x w;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition vm_methods : method_model vector_world nat unit vector_error := {|
  method_attrs := vm_attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ f xs, vector_body f (VectorArgs xs []);
  drop_target := λ t err w after, after = vector_log w (ReleaseFunction t err)
|}.

Definition vm_calls : call_model vector_world nat vector_error := {|
  tuple_args := λ _ x, x = 11;
  dict_args := λ _ _, False;
  dispatch := λ _ f, if Nat.eqb f 4 then VectorCall else NotCallable;
  invoke := λ _ _ _ _ _ _ _, False;
  actual_type := λ w x, match vm_graph (changed_method w) !! x with
    | Some (Some d) => class_id d | _ => 7 end;
  is_type := λ w, is_class (vm_graph (changed_method w));
  flags := λ _ _, 0%Z;
  subtype := λ _ x y, Nat.eqb x y;
  test_type := λ _ _ _ _ _ _, False;
  type_field_value := λ _ _ _ _ _, False;
  is_text := λ _ x, x = 9 ∨ x = 10
|}.

Definition vm_base : vector_model vector_world nat unit unit vector_error := {|
  calls := vm_calls;
  methods := vm_methods;
  name_key := λ _ k, if Nat.eqb k 10 then Some tt else None;
  lookup_method := λ _ _ _ _ _, False;
  keyword_call := vector_body
|}.

Definition vm_lookup : method_lookup vector_world nat vector_error := {|
  ordinary_access := λ _ _ _, false;
  direct_descriptor := λ _ f, Nat.eqb f 4;
  attribute_access := λ _ _ _ _ _, False;
  opaque_method := λ _ _ _ _ _, False
|}.

Definition vm := install_method_lookup vm_base vm_lookup.
Definition vm_args := VectorArgs [12] [(10,12)].
Definition vm_empty := VectorArgs ([] : list nat) [].
Definition vm_initial m := after_getter 6 (before_vector m).
Definition first_vector m := after_function (Target 4 None) vm_args (vm_initial m).
Definition second_vector := after_function (Target 4 (Some 6)) (method_input 6 vm_args)
  (first_vector VectorSuccess).
Definition run_vector x a := method vm 9 x a.

Lemma vm_stable names : lookup_preserves_names vm names.
Proof.
  intros name x a w found mid [[_ [Hnames _]] _] Hlookup.
  split; last done. destruct names as [n|]; last done.
  destruct Hnames as (d & Hd & Hkind).
  change (object_at (vm_graph (changed_method w)) n d) in Hd.
  destruct (decide (n = 5)) as [->|H5].
  { destruct (changed_method w); rewrite /object_at /vm_graph lookup_insert_eq in Hd;
      [discriminate|injection Hd as <-; discriminate]. }
  destruct (decide (n = 3)) as [->|H3].
  { destruct (changed_method w); rewrite /object_at /vm_graph lookup_insert_ne // lookup_insert_eq in Hd;
      injection Hd as <-; discriminate. }
  exists d. split; last done.
  change (object_at (vm_graph (changed_method mid)) n d).
  have H5' : 5 ≠ n by congruence.
  have H3' : 3 ≠ n by congruence.
  rewrite /object_at /vm_graph (lookup_insert_ne _ 5 n) // (lookup_insert_ne _ 3 n) // in Hd.
  by rewrite /object_at /vm_graph (lookup_insert_ne _ 5 n) // (lookup_insert_ne _ 3 n).
Qed.

Lemma vm_ready x w :
  live (heap_of vm w) x -> ready vm MethodEntry w 9 (Some 11) (method_input x vm_args).
Proof.
  intros Hx. have Hv : live (heap_of vm w) 12 by exists (vm_obj 7).
  split; last by split; first left.
  split; first by constructor; last constructor; last constructor; last constructor.
  split; first by exists vm_keys.
  split; first by rewrite list_elem_of_singleton.
  constructor; [intros Hbad; inversion Hbad|constructor].
Qed.

Lemma vm_function w a :
  effect_at (direct vm_base 4 a) w (function_answer (vector_scenario w) a)
    (vector_log w (FunctionArgs a)).
Proof.
  intros out after.
  have Hbody : vector_function vm_methods vector_body 4 a = vector_body 4 a
    by destruct a as [xs [|pair kw]].
  rewrite /direct Hbody.
  split; first by intros [[_ ?] _].
  intros H. split; [by split|by destruct out].
Qed.

Lemma vm_forward x b a w :
  let t := selected_target x (4,b) in
  let args := forwarded_args x a (4,b) in
  effect_at (forward vm_base x a (4,b)) w (function_answer (vector_scenario w) args)
    (after_function t args w).
Proof.
  intros t args.
  exact (cleanup_at _ (drop_target vm_methods) t w _ _ (after_function t args w)
    (vm_function w args) (λ _, iff_refl _)).
Qed.

Lemma direct_projection x b a w :
  lookup_source vm_attrs vm_lookup x 9 w = UseProjected 4 b ->
  let t := selected_target x (4,b) in
  let args := forwarded_args x a (4,b) in
  effect_at (run_vector x a) w (function_answer (vector_scenario w) args)
    (after_function t args w).
Proof.
  intros Hchoice t args out after. rewrite /run_vector /vm
    (projected_forward vm_base vm_lookup 9 x w 4 b a out after Hchoice).
  exact (vm_forward x b a w out after).
Qed.

Lemma shared_descriptor w a :
  effect_at (run_vector 2 a) w (function_answer (vector_scenario w) (method_input 2 a))
    (after_function (Target 4 (Some 2)) (method_input 2 a) w).
Proof. exact (direct_projection 2 true a w (eq_refl _)). Qed.

Lemma shared_shadow w a :
  effect_at (run_vector 1 a) w (function_answer (vector_scenario w) a)
    (after_function (Target 4 None) a w).
Proof. destruct a. exact (direct_projection 1 false _ w (eq_refl _)). Qed.

Lemma getter_method x m :
  x = 6 ∨ x = 8 ->
  effect_at (lookup_method vm x 9) (before_vector m)
    (match m with GetterRaises => Raised GetterError | _ => Returned (4,false) end)
    (after_getter x (before_vector m)).
Proof.
  intros Hx out after.
  have Hchoice : lookup_source vm_attrs vm_lookup x 9 (before_vector m) = UseGeneric
    by destruct Hx as [->| ->].
  change (lookup_method vm x 9) with (get_method vm_attrs vm_lookup x 9).
  rewrite (generic_method _ _ _ _ _ _ _ Hchoice) as_bound_exact.
  have Hread : ∀ answer, generic_get vm_attrs x 9 (before_vector m) answer after <->
    answer = getter_answer m ∧ after = after_getter x (before_vector m).
  { intros answer.
    have Hname : plain_name vm_attrs (before_vector m) x 9 = Some run_name by done.
    have Hroute : read_route_at vm_attrs (before_vector m) x run_name = CallGetter 5 tt
      by destruct Hx as [->| ->].
    rewrite /generic_get Hname Hroute.
    change (5 = 5 ∧ answer = getter_answer m ∧ after = after_getter x (before_vector m) <->
      answer = getter_answer m ∧ after = after_getter x (before_vector m)).
    split; [by intros [_ ?]|by split]. }
  destruct out as [[f b]|e]; rewrite Hread; destruct m; simpl;
    split; intros H; repeat match type of H with _ ∧ _ => destruct H as [? H] end;
    simplify_eq; done.
Qed.

Lemma callback_first m a :
  m ≠ GetterRaises ->
  effect_at (run_vector 6 a) (before_vector m) (function_answer m a)
    (after_function (Target 4 None) a (vm_initial m)).
Proof.
  intros Hm. destruct a as [xs kw].
  apply (chain_success_at _ _ (4,false) _ (vm_initial m)).
  - have Hget := getter_method 6 m (or_introl (eq_refl _)). by destruct m.
  - exact (vm_forward 6 false (VectorArgs xs kw) (vm_initial m)).
Qed.

Lemma callback_lookup_error a :
  effect_at (run_vector 6 a) (before_vector GetterRaises) (Raised GetterError)
    (vm_initial GetterRaises).
Proof. apply chain_error_at. exact (getter_method 6 GetterRaises (or_introl (eq_refl _))). Qed.

Lemma callback_after_replacement :
  effect_at (run_vector 6 vm_args) (first_vector VectorSuccess) (Returned 12) second_vector.
Proof. exact (direct_projection 6 true vm_args (first_vector VectorSuccess) (eq_refl _)). Qed.

Lemma first_and_second :
  vector_events second_vector = [BindAt 6; ReleaseDescriptor None;
    FunctionArgs vm_args; ReleaseFunction (Target 4 None) None;
    FunctionArgs (method_input 6 vm_args); ReleaseFunction (Target 4 (Some 6)) None].
Proof. done. Qed.

Definition first_answer m :=
  match m with GetterRaises => Raised GetterError | _ => function_answer m vm_args end.
Definition first_after m :=
  match m with GetterRaises => vm_initial m | _ => first_vector m end.

Lemma first_callback m :
  effect_at (run_vector 6 vm_args) (before_vector m) (first_answer m) (first_after m).
Proof.
  destruct m as [| |]; [apply (callback_first VectorSuccess)|apply callback_lookup_error|
    apply (callback_first FunctionRaises)]; done.
Qed.

Lemma direct_self :
  effect_at (run_vector 2 vm_empty) (before_vector VectorSuccess) (Returned 2)
    (after_function (Target 4 (Some 2)) (method_input 2 vm_empty) (before_vector VectorSuccess)).
Proof. exact (shared_descriptor _ _). Qed.

Lemma shadow_no_self :
  effect_at (run_vector 1 vm_empty) (before_vector VectorSuccess) (Returned 12)
    (after_function (Target 4 None) vm_empty (before_vector VectorSuccess)).
Proof. exact (shared_shadow _ _). Qed.
