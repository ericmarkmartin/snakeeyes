From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Evaluation FrameScopes
  VectorArguments Interop NativeExamples CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame StackProgram SavedGlobalModel
  SavedGlobalProgram RelayBinding RelayResult ParameterCall ParameterReport RelayParameters
  EvaluationEntry EvaluationSetup.

Definition thunk_site := ActivationPath RelayThunk 3 [].
Definition outer_site xs := ActivationPath RelayOuter 10 xs.
Definition thunk_environment := Env 4 11 None.
Definition thunk_scopes := scopes binding_state (activation_path relay_frame nat) nat nat.
Definition activation_in_relay := run_activation id relay_dispatch binding_api relay_bodies
  (callbacks (reject_call 7)).

(* This small evaluator accepts just the thunk code object through
   eval_code. The registry can lend its existing function 3. The
   namespace supplies its own builtins. The separate frame object 6
   can be entered before the edit, with no exception injected.
   The underlying scopes still control release of the temporary. *)
Definition thunk_engine (sc : thunk_scopes) :
    evaluator binding_state (activation_path relay_frame nat) nat nat :=
  {| frames := sc;
     code_shape := λ _ co, if bool_decide (co = 4) then Some (Shape 0 0) else None;
     dictionary := λ _ g, g = 11;
     mapping := λ _ ns, ns = 11;
     cells := λ _ _ _, False;
     find_builtins := λ g, if bool_decide (g = 11) then succeed (Some 11) else impossible_effect;
     module_dict := λ _ _, None;
     make_defaults := λ _, impossible_effect;
     make_names := λ _, impossible_effect;
     reserve_vector := λ _ _ _ _, False;
     populate := λ _ _ _ _ _, False;
     free_vector := λ _ _ _, False;
     construct := λ d, if bool_decide (body _ d = 4 ∧ globals_object _ d = 11 ∧
       builtins_object _ d = 11 ∧ positional_defaults _ d = None ∧ named_defaults _ d = None ∧
       closed_over _ d = None) then succeed 3 else impossible_effect;
     prepare := λ f ns args names, if bool_decide (f = 3 ∧ ns = 11 ∧
       vector_positional args = [] ∧ vector_keywords args = [] ∧ names = None)
       then succeed thunk_site else impossible_effect;
     dispatch := λ a flag err, match flag,err with
       | 0%Z,None => activation_in_relay a
       | _,_ => impossible_effect
       end;
     activation := λ _ obj, if bool_decide (obj = 6) then Some thunk_site else None;
     executable := λ w a flag err,
       a = thunk_site ∧ w ≠ EchoInstalled ∧ flag = 0%Z ∧ err = None |}.

Section Engine.
  Variable sc : thunk_scopes.
  Local Notation engine := (thunk_engine sc).

  Lemma relay_routes : activation_routes engine id relay_calls.
  Proof.
    apply (python_activation_routes engine id relay_dispatch binding_api relay_bodies
      (callbacks (reject_call 7))). done.
  Qed.

  Lemma selected_thunk w : activation_selected id relay_calls thunk_site w.
  Proof. reflexivity. Qed.

  (* The positional and named calls use exactly the same dispatch
     after preparation. This statement applies to accepted packets,
     independent of the error-reporting policy. *)
  Theorem packet_dispatch c xs spare w r u :
    packet_plan (outer_packet c) = Some (xs,spare) ->
    (parameter_call (reserved_report 7) relay_calls (outer_packet c) w r u <->
      eval_frame engine (outer_site xs) w r u).
  Proof.
    intros Hplan. apply (packet_enters engine id relay_calls _ _ _ _ spare relay_routes).
    - done.
    - by destruct c.
    - rewrite outer_plan in Hplan. by destruct c; try done; injection Hplan as <- <-.
  Qed.

  Lemma authorized_thunk w obj a flag err :
    may_enter engine w obj a flag err <->
      obj = 6 ∧ a = thunk_site ∧ w ≠ EchoInstalled ∧ flag = 0%Z ∧ err = None.
  Proof.
    rewrite /may_enter /thunk_engine /=. case_bool_decide; naive_solver.
  Qed.

  Lemma thunk_environment_valid w : valid engine w thunk_environment empty.
  Proof.
    split; first done. split; first done. split; first done.
    by exists (Shape 0 0); repeat constructor.
  Qed.

  Lemma thunk_prepared w :
    effect_at (prepare_code engine thunk_environment) w (Returned (3,thunk_site)) w.
  Proof.
    intros r u. rewrite /prepare_code /Evaluation.resolve /prepare_invoke.
    split.
    - intros (b & t & (v & mid & [-> ->] & -> & ->) & init).
      destruct init as (fn & made & [-> ->] & Hready).
      destruct r as [[x a]|e].
      + destruct Hready as [-> [[= ->] ->]]. done.
      + by destruct Hready as (_ & [Hbad _] & _).
    - intros [-> ->]. exists (Returned 11),w. split.
      + by exists (Returned (Some 11)),w.
      + by exists (Returned 3),w.
  Qed.

  Theorem thunk_dispatch w : effect_at (eval_frame engine thunk_site) w
    (switch_answer w) EchoInstalled.
  Proof.
    intros out u. rewrite -(relay_routes _ _ (selected_thunk w)).
    rewrite (triggered_relay relay_dispatch binding_api (callbacks (reject_call 7))
      w (switch_answer w) EchoInstalled eq_refl (trigger_at w)).
    destruct (switch_answer w) as [y|e]; last done.
    by rewrite (call_selected relay_calls 8 [y] EchoInstalled (NativeEntry Echo) eq_refl)
      native_echo_run.
  Qed.

  (* Retain the actual release transition. The descriptor commits its
     assignment before cleanup, even when the frame raises. *)
  Theorem thunk_evaluation w r u :
    eval_code engine thunk_environment w r u <->
    r = switch_answer w ∧ FrameScopes.release sc 3 (pending r) EchoInstalled u.
  Proof.
    rewrite eval_code_prepared. split.
    - intros (p & t & Hinit & Hfinish). apply (thunk_prepared w) in Hinit as [-> ->].
      destruct Hfinish as (mid & Hbody & Hdrop).
      apply (thunk_dispatch w) in Hbody as [-> ->]. done.
    - intros [-> Hdrop]. exists (Returned (3,thunk_site)),w. split; first by apply thunk_prepared.
      exists EchoInstalled. split; [by apply thunk_dispatch|done].
  Qed.
End Engine.
