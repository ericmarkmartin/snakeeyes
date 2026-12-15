From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Methods Operators
  OperatorPhase Calls Comparison MethodComparison.

(* A deterministic attempt is enough to expose the next lookup world
   or settle the result immediately. *)
Lemma phase_known_attempt {W O S E} (invoke : S -> effect W (option O) E)
    fallback s rest w out after answer next :
  (forall r mid, invoke s w r mid <-> r = answer /\ mid = next) ->
  phase invoke (s::rest) w fallback out after <->
    match answer with
    | Returned None => phase invoke rest next fallback out after
    | Returned (Some obj) => out = Returned obj /\ after = next
    | Raised e => out = Raised e /\ after = next
    end.
Proof.
  intros Hfirst. rewrite phase_step. split.
  - intros [(v & -> & Hv)|[(e & -> & He)|(mid & Hnone & Hrest)]].
    + apply Hfirst in Hv as [<- ->]. done.
    + apply Hfirst in He as [<- ->]. done.
    + apply Hfirst in Hnone as [<- ->]. done.
  - destruct answer as [[v|]|e].
    + intros [-> ->]. left. exists v. split; first done. by apply Hfirst.
    + intros Htail. right. right. exists next. split; last done. by apply Hfirst.
    + intros [-> ->]. right. left. exists e. split; first done. by apply Hfirst.
Qed.

(* Base class 0 has an instance 2. Its strict subclass 1 has an
   instance 3 with a shadowing __gt__ attribute. Method 6 is reached
   through the subclass, and the first callback replaces method 4
   on the base with method 5. Object 7 is NotImplemented. Method 5
   returns object 8, whose truth value is false. *)
Inductive reverse_behavior := Refuse | BodyFails | GetterFails.
Inductive reverse_error := BodyError | GetterError | StaleMethod | UnsupportedOrder.
Inductive reverse_event :=
| InvokeGetter
| InvokeFunction (f : nat) (args : list nat)
| ReleaseFunction (f : nat) (err : option reverse_error)
| ClearError (err : reverse_error)
| TestResult (value : nat)
| ReleaseResult (value : nat) (err : option reverse_error).

Record reverse_world := ReverseWorld {
  behavior : reverse_behavior;
  events : list reverse_event
}.
Definition initial_reverse mode := ReverseWorld mode [].
Definition emit w event := ReverseWorld (behavior w) (events w ++ [event]).

Definition base_function w := match events w with [] => 4 | _ => 5 end.
Definition plain := ObjectRecord 0 Objects.Ordinary ∅ [].
Definition base_record w := ObjectRecord 0 (ClassBases []) {[comparison_name Less := base_function w]} [].
Definition subclass_record := ObjectRecord 0 (ClassBases [0]) {[comparison_name Greater := 6]} [].
Definition shadow := ObjectRecord 1 Objects.Ordinary {[comparison_name Greater := 4]} [].
Definition comparison_graph w : object_heap nat :=
  <[0 := Some (base_record w)]> (<[1 := Some subclass_record]> (<[3 := Some shadow]>
    (gset_to_gmap (Some plain) ({[2;4;5;6;7;8;9;10]} : gset nat)))).

Definition reverse_attrs : attribute_model reverse_world nat unit reverse_error := {|
  graph := comparison_graph;
  ancestors := λ _ cls, if Nat.eqb cls 1 then [0] else [];
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ f _ w out after, match behavior w, f with
    | GetterFails, 6 => out = Raised GetterError /\ after = emit w InvokeGetter
    | _, _ => False
    end;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition reverse_answer mode f : api_result nat reverse_error :=
  match f, mode with
  | 6, Refuse => Returned 7
  | 6, _ => Raised BodyError
  | 5, _ => Returned 8
  | _, _ => Raised StaleMethod
  end.

Definition reverse_methods : method_model reverse_world nat unit reverse_error := {|
  method_attrs := reverse_attrs;
  direct_plan := λ w f _, match behavior w, f with
     | GetterFails, 6 => None
     | _, _ => Some FunctionDescriptor
     end;
  call_function := λ f args w out after,
    out = reverse_answer (behavior w) f /\ after = emit w (InvokeFunction f args);
  drop_target := λ t err w after, after = emit w (ReleaseFunction (method_function t) err)
|}.

Definition reverse_protocol : comparison_protocol reverse_world nat reverse_error := {|
  has_comparison := λ _ _, true;
  boolean_object := λ b, if b then 10 else 9;
  declined_object := 7;
  text_view := λ _ _, None;
  check_depth := succeed tt;
  clear_lookup_error := λ e w after, after = emit w (ClearError e);
  release_comparison := λ v e w after, after = emit w (ReleaseResult v e);
  unsupported_order := λ _ _ _ w e after, e = UnsupportedOrder /\ after = w;
  result_truth := λ obj w out after, out = Returned (Nat.eqb obj 10) /\ after = emit w (TestResult obj)
|}.

Definition reverse_model := method_comparisons reverse_methods reverse_protocol.

Definition first_answer mode : api_result (option nat) reverse_error :=
  match mode with BodyFails => Raised BodyError | _ => Returned None end.

Definition first_world mode := ReverseWorld mode
  (match mode with
   | Refuse => [InvokeFunction 6 [3;2]; ReleaseFunction 6 None; ReleaseResult 7 None]
   | BodyFails => [InvokeFunction 6 [3;2]; ReleaseFunction 6 (Some BodyError)]
   | GetterFails => [InvokeGetter; ClearError GetterError; ReleaseResult 7 None]
   end).

Definition object_answer mode : api_result nat reverse_error :=
  match mode with BodyFails => Raised BodyError | _ => Returned 8 end.
Definition object_world mode :=
  match mode with
  | BodyFails => first_world mode
  | _ => emit (emit (first_world mode) (InvokeFunction 5 [2;3])) (ReleaseFunction 5 None)
  end.

Lemma reverse_lookup mode :
  prefer_reverse reverse_model (initial_reverse mode) 2 3 = true /\
  lookup_comparison reverse_methods reverse_protocol Greater (initial_reverse mode) 3 =
    ComparisonDescriptor 6 /\
  field_at (comparison_graph (initial_reverse mode)) 3 (comparison_name Greater) = Some 4 /\
  lookup_comparison reverse_methods reverse_protocol Less (initial_reverse mode) 2 =
    ComparisonDescriptor 4 /\
  lookup_comparison reverse_methods reverse_protocol Less (first_world mode) 2 =
    ComparisonDescriptor 5.
Proof. destruct mode; repeat split; reflexivity. Qed.

Lemma reverse_getter out after :
  prepare_target reverse_methods 6 3 (initial_reverse GetterFails) out after <->
  out = Raised GetterError /\ after = emit (initial_reverse GetterFails) InvokeGetter.
Proof.
  have Hdirect : direct_target reverse_methods 6 3 (initial_reverse GetterFails) = None by done.
  rewrite /prepare_target Hdirect /chain. split.
  - by intros (r & mid & [-> ->] & Hnext).
  - intros [-> ->]. exists (Raised GetterError), (emit (initial_reverse GetterFails) InvokeGetter).
    done.
Qed.


Definition function_world f x y w :=
  emit (emit w (InvokeFunction f [x;y])) (ReleaseFunction f (pending (reverse_answer (behavior w) f))).

Lemma direct_trace f x y w out after :
  compare_target reverse_methods reverse_protocol y (Target f (Some x)) w out after <->
    match reverse_answer (behavior w) f with
    | Returned value => inspect_result reverse_protocol value (function_world f x y w) out after
    | Raised e => out = Raised e /\ after = function_world f x y w
    end.
Proof.
  rewrite /compare_target /chain /cleanup. split.
  - by intros (r & mid & (first & [-> ->] & ->) & Hnext).
  - intros Hnext. exists (reverse_answer (behavior w) f), (function_world f x y w).
    split; last done. by exists (emit w (InvokeFunction f [x;y])).
Qed.

Lemma reverse_attempt mode out after :
  attempt reverse_model Less 2 3 true (initial_reverse mode) out after <->
  out = first_answer mode /\ after = first_world mode.
Proof.
  destruct (reverse_lookup mode) as (_ & Hlookup & _).
  change (method_attempt reverse_methods reverse_protocol Greater 3 2 (initial_reverse mode)
    out after <-> out = first_answer mode /\ after = first_world mode).
  destruct mode.
  - rewrite (direct_comparison _ _ _ _ _ _ _ (Target 6 (Some 3)) _ _ Hlookup (eq_refl _)).
    by rewrite direct_trace.
  - rewrite (direct_comparison _ _ _ _ _ _ _ (Target 6 (Some 3)) _ _ Hlookup (eq_refl _)).
    by rewrite direct_trace.
  - rewrite /method_attempt Hlookup /compare_descriptor. split.
    + intros (r & first & Hprep & Hnext). apply reverse_getter in Hprep as [-> ->].
      by destruct Hnext as (ready & -> & -> & ->).
    + intros [-> ->]. exists (Raised GetterError), (emit (initial_reverse GetterFails) InvokeGetter).
      split; first by apply reverse_getter.
      by exists (ReverseWorld GetterFails [InvokeGetter; ClearError GetterError]).
Qed.

Lemma replacement_attempt mode out after :
  attempt reverse_model Less 2 3 false (first_world mode) out after <->
  out = Returned (Some 8) /\ after = function_world 5 2 3 (first_world mode).
Proof.
  destruct (reverse_lookup mode) as (_ & _ & _ & _ & Hlookup).
  change (method_attempt reverse_methods reverse_protocol Less 2 3 (first_world mode)
    out after <-> out = Returned (Some 8) /\ after = function_world 5 2 3 (first_world mode)).
  have Hdirect : direct_target reverse_methods 5 2 (first_world mode) =
    Some (Target 5 (Some 2)) by destruct mode.
  rewrite (direct_comparison _ _ _ _ _ _ _ _ _ _ Hlookup Hdirect) direct_trace. by destruct mode.
Qed.

Lemma reverse_comparison mode out after :
  compare_call reverse_model Less 2 3 (initial_reverse mode) out after <->
  out = object_answer mode /\ after = object_world mode.
Proof.
  have Henter : compare_call reverse_model Less 2 3 (initial_reverse mode) out after <->
    phase (attempt reverse_model Less 2 3) [true; false] (initial_reverse mode)
      (Calls.fallback reverse_model Less 2 3) out after.
  { rewrite compare_call_effect /comparison_body /chain. split.
    - by intros (r & mid & [-> ->] & Hrun).
    - intros Hrun. by exists (Returned tt), (initial_reverse mode). }
  rewrite Henter (phase_known_attempt _ _ _ _ _ _ _ _ _ (reverse_attempt mode)).
  destruct mode.
  - by apply (phase_known_attempt _ _ _ _ _ _ _ _ _ (replacement_attempt Refuse)).
  - done.
  - by apply (phase_known_attempt _ _ _ _ _ _ _ _ _ (replacement_attempt GetterFails)).
Qed.


Definition boolean_answer mode : api_result bool reverse_error :=
  match mode with BodyFails => Raised BodyError | _ => Returned false end.
Definition boolean_world mode :=
  match mode with
  | BodyFails => object_world mode
  | _ => emit (emit (object_world mode) (TestResult 8)) (ReleaseResult 8 None)
  end.

Lemma reverse_boolean mode out after :
  compare_bool reverse_model Less 2 3 (initial_reverse mode) out after <->
  out = boolean_answer mode /\ after = boolean_world mode.
Proof.
  rewrite compare_bool_effect.
  change (chain (compare_call reverse_model Less 2 3) (truth_and_release reverse_model)
    (initial_reverse mode) out after <-> out = boolean_answer mode /\ after = boolean_world mode).
  split.
  - intros (r & mid & Hcompare & Htest).
    apply reverse_comparison in Hcompare as [-> ->].
    destruct mode; [|done|]; by destruct Htest as (next & [-> ->] & ->).
  - intros [-> ->]. exists (object_answer mode), (object_world mode).
    split; first by apply reverse_comparison.
    destruct mode; [|done|].
    + by exists (emit (object_world Refuse) (TestResult 8)).
    + by exists (emit (object_world GetterFails) (TestResult 8)).
Qed.
