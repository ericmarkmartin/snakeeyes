From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace FrameScopes Evaluation
  VectorArguments Interop NativeExamples NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import Expression StackProgram SavedGlobalModel SavedGlobalProgram
  RelayBinding RelayResult ParameterPlan ParameterCall ParameterReport RelayParameters EvaluationEntry
  EvaluationExtended ThunkEvaluation.

(* def outer(trigger=target_name): return target(trigger)
   Object 12 is the string target_name. Keyword trigger has spelling
   trigger_key and identity 13. The named call overrides the default
   with thunk 3. The default call uses no keyword-vector storage. *)
Definition extended_environment := Env 9 11 None.
Definition extended_inputs (named : bool) :=
  Params (VectorArgs [] (if named then [(13,3)] else [])) [12] None None.
Definition extended_packet named :=
  Packet 10 outer_layout (extended_inputs named) (if named then [trigger_key] else []).
Definition extended_declaration (_ : binding_state) f layout ds :=
  f = 10 ∧ layout = outer_layout ∧ ds = [12].
Definition supplied_values (named : bool) := if named then [3] else [12].
Definition supplied_names (named : bool) := if named then Some 15 else None.
Definition supplied_storage (named : bool) := if named then Some (15,1) else None.
Definition prepared_outer named : extended_context (activation_path relay_frame nat) nat :=
  (16,(supplied_storage named,(10,outer_site (supplied_values named)))).

Lemma extended_plan named :
  packet_plan (extended_packet named) =
    Some (supplied_values named,if named then [12] else []).
Proof. by destruct named. Qed.

Lemma extended_packet_valid named w :
  packet_valid binding_strings extended_declaration w (extended_packet named).
Proof.
  destruct (binding_names_valid w) as [_ H]. apply Forall_cons in H as [H _].
  have Hnames : NoDup (parameter_names outer_layout) by apply NoDup_singleton.
  destruct named; split; first done.
  all: split; first done. all: split; first done. all: split.
  all: try (unfold ParameterPlan.layout_valid; split; [exact Hnames|repeat constructor]).
  - constructor; [by split|constructor].
  - constructor.
Qed.

(* Both temporary tuples already exist with the required immutable
   payloads. This runtime may lend them and fill the argument vector
   from the evaluated values without modifying either tuple. *)
Lemma evaluation_tuples w :
  (∃ d, object_at (binding_heap w) 16 d ∧ kind d = TupleItems [12]) ∧
  (∃ d, object_at (binding_heap w) 15 d ∧ kind d = TupleItems [13]).
Proof. split; [by exists (global_names [12])|by exists (global_names [13])]. Qed.

Definition prepare_outer named :=
  chain (prepare_packet (reserved_report (W:=binding_state) 7) (extended_packet named))
    (λ ready, succeed (outer_site ready.2)).

(* Keep allocation capacity explicit. Either outcome at this
   particular reservation site is a separate runtime profile. *)
Definition outer_engine (sc : thunk_scopes) (space : bool) :
    evaluator binding_state (activation_path relay_frame nat) nat nat :=
  {| frames := sc;
     code_shape := λ _ co, if bool_decide (co = 9) then Some (Shape 1 0) else None;
     dictionary := λ _ g, g = 11;
     mapping := λ _ ns, ns = 11;
     cells := λ _ _ _, False;
     find_builtins := λ g, if bool_decide (g = 11) then succeed (Some 11) else impossible_effect;
     module_dict := λ _ _, None;
     make_defaults := λ ds, if bool_decide (ds = [12]) then succeed 16 else impossible_effect;
     make_names := λ count, if bool_decide (count = 1) then succeed 15 else impossible_effect;
     reserve_vector := λ count w ok u, count = 1 ∧ ok = space ∧ u = w;
     populate := λ names keys vals w u, names = 15 ∧ keys = [13] ∧ vals = [3] ∧ u = w;
     free_vector := λ count w u, count = 1 ∧ u = w;
     construct := λ d, if bool_decide (body _ d = 9 ∧ globals_object _ d = 11 ∧
       builtins_object _ d = 11 ∧ positional_defaults _ d = Some 16 ∧ named_defaults _ d = None ∧
       closed_over _ d = None) then succeed 10 else impossible_effect;
     prepare := λ f ns args names, if bool_decide (f = 10 ∧ ns = 11 ∧ vector_positional args = [])
       then if bool_decide (names = None ∧ vector_keywords args = []) then prepare_outer false
       else if bool_decide (names = Some 15 ∧ vector_keywords args = [(13,3)]) then prepare_outer true
       else reject (λ w e u, e = 7 ∧ u = w)
       else impossible_effect;
     dispatch := λ a flag err, match flag,err with
       | 0%Z,None => activation_in_relay a
       | _,_ => impossible_effect
       end;
     activation := λ _ _, None;
     executable := λ _ _ _ _, False |}.

Section Dispatch.
  Variable sc : thunk_scopes.
  Variable space : bool.
  Local Notation engine := (outer_engine sc space).

  Lemma outer_routes : activation_routes engine id relay_calls.
  Proof.
    apply (python_activation_routes engine id relay_dispatch binding_api relay_bodies
      (callbacks (reject_call 7))). done.
  Qed.

  Lemma outer_authorized w named :
    valid engine w extended_environment (extended_inputs named) ∧
    safe_counts 1 (extended_inputs named).
  Proof.
    split.
    - split; first done. split; first done. split; first done.
      by exists (Shape 1 0); repeat constructor.
    - by destruct named; repeat split; vm_compute.
  Qed.

  Lemma outer_selected named w :
    activation_selected id relay_calls (outer_site (supplied_values named)) w.
  Proof. by destruct named. Qed.

  Lemma assigned_values named w :
    effect_at (prepare engine 10 11 (arguments (extended_inputs named)) (supplied_names named))
      w (Returned (outer_site (supplied_values named))) w.
  Proof.
    have Haction : prepare engine 10 11 (arguments (extended_inputs named)) (supplied_names named) =
        prepare_outer named by destruct named.
    rewrite Haction /prepare_outer /prepare_packet extended_plan.
    intros r u. split.
    - by intros (x & t & [-> ->] & H).
    - intros H. by exists (Returned (10,supplied_values named)),w.
  Qed.
End Dispatch.

Definition outer_result_id (named : bool) w :=
  if named then relay_answer w else
    match w with EchoInstalled => Returned 12 | _ => Raised 7 end.
Definition outer_result_world (named : bool) w := if named then EchoInstalled else w.

Lemma outer_call named w :
  effect_at (call relay_calls 10 (supplied_values named))
    w (outer_result_id named w) (outer_result_world named w).
Proof.
  intros r u.
  destruct named; first apply relay_effect.
  rewrite (resolved_relay relay_dispatch binding_api (callbacks (reject_call 7))
    12 w (selected_target w) w eq_refl (target_at w)).
  destruct w; last by rewrite (call_selected relay_calls 8 [12] EchoInstalled
    (NativeEntry Echo) eq_refl) native_echo_run.
  all: by rewrite (call_selected relay_calls 5 [12] _ (NativeEntry Relay) eq_refl)
    native_relay_run (call_selected relay_calls 12 [] _ OtherEntry eq_refl) native_external_run.
Qed.

Lemma outer_returns sc space named w :
  effect_at (eval_frame (outer_engine sc space) (outer_site (supplied_values named)))
    w (outer_result_id named w) (outer_result_world named w).
Proof.
  intros r u. rewrite -(outer_routes sc space _ _ (outer_selected named w)). apply outer_call.
Qed.
