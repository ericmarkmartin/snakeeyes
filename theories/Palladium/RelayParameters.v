From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Text Metadata
  CodeNames Evaluation VectorArguments CallExecution NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame StackProgram
  SavedGlobalModel SavedGlobalProgram RelayBinding RelayResult ParameterPlan ParameterCall
  ParameterFrames ParameterReport.

Local Open Scope string_scope.

(* def outer(trigger=thunk): return target(trigger)

   Here the formal name is trigger, matching name object 13 in this
   model. The lowered frame uses the internal name thunk. *)
Definition outer_signature :=
  Body 9 ["trigger"] target_table
    (Expr.Return (Expr.Call (Expr.Global 0) [Expr.Local "trigger"])).
Definition outer_layout := parameter_signature Metadata.ascii 0 outer_signature.

Lemma same_outer_frame xs :
  lower_frame outer_signature xs = lower_frame (relay_bodies RelayOuter) xs.
Proof. by destruct xs as [|x [|y xs]]. Qed.

Lemma same_outer_execution {W} (api : expression_runtime W nat) xs w r u :
  frame_execution outer_signature api xs w r u <->
    frame_execution (relay_bodies RelayOuter) api xs w r u.
Proof. by rewrite /frame_execution same_outer_frame. Qed.

(* The positional default is the already evaluated function object 3.
   In the AliasKey case the caller supplies the name object as its own
   value. Its two references have different roles. *)
Inductive outer_case := UseDefault | PassOnce | NamedArgument | AliasKey |
    ConflictingValue | RepeatedName | UnknownName.

Definition outer_packet c : call_packet nat :=
  let args xs kv names := Packet 10 outer_layout
    (Params (VectorArgs xs kv) [3] None None) names in
  match c with
  | UseDefault => args [] [] []
  | PassOnce => args [3] [] []
  | NamedArgument => args [] [(13,3)] [trigger_key]
  | AliasKey => args [] [(13,13)] [trigger_key]
  | ConflictingValue => args [3] [(13,3)] [trigger_key]
  | RepeatedName => args [] [(13,3);(13,3)] [trigger_key;trigger_key]
  | UnknownName => args [] [(12,3)] [target_key]
  end.
Definition outer_declaration (_ : binding_state) f layout defaults :=
  f = 10 ∧ layout = outer_layout ∧ defaults = [3].

Lemma outer_plan c :
  packet_plan (outer_packet c) =
  match c with
  | UseDefault => Some ([3],[])
  | PassOnce | NamedArgument => Some ([3],[3])
  | AliasKey => Some ([13],[3])
  | _ => None
  end.
Proof. by destruct c. Qed.

Lemma assigned_outer c xs spare :
  packet_plan (outer_packet c) = Some (xs,spare) ->
  lower_frame outer_signature xs =
    Some [LoadNameLiteral 0;ResolveGlobal;ReadLocal 0;InvokeObject 1] ∧
  (body_locals outer_signature xs).*2 = body_inputs xs.
Proof.
  intros Hplan.
  eapply (checked_frame Metadata.ascii 0 outer_signature (outer_packet c));
    [by destruct c|exact Hplan|done].
Qed.

Lemma outer_valid c w :
  packet_valid binding_strings outer_declaration w (outer_packet c).
Proof.
  destruct (binding_names_valid w) as [Ht Hk].
  apply Forall_cons in Ht as [Ht _]. apply Forall_cons in Hk as [Hk _].
  have Htarget : string_view binding_strings w 12 target_key by exact Ht.
  have Htrigger : string_view binding_strings w 13 trigger_key by exact Hk.
  have Hnames : NoDup (parameter_names outer_layout) by apply NoDup_singleton.
  destruct c; split; first done.
  all: split; first done. all: split; first done. all: split.
  all: try (unfold layout_valid; split; [exact Hnames|repeat constructor]).
  all: repeat (constructor; [split; [done|first [exact Htarget|exact Htrigger]]|]).
  all: constructor.
Qed.

Definition outer_expected c w : api_result nat nat * binding_state :=
  match c with
  | UseDefault | PassOnce | NamedArgument => (relay_answer w,EchoInstalled)
  | AliasKey => match w with
                | EchoInstalled => (Returned 13,w)
                | _ => (Raised 7,w)
                end
  | _ => (Raised 7,w)
  end.

Lemma outer_alias_key w :
  effect_at (call relay_calls 10 [13]) w (outer_expected AliasKey w).1
    (outer_expected AliasKey w).2.
Proof.
  intros out u. rewrite (resolved_relay relay_dispatch binding_api (callbacks (reject_call 7))
    13 w (selected_target w) w eq_refl (target_at w)).
  destruct w; last by rewrite (call_selected relay_calls 8 [13] EchoInstalled
    (NativeEntry Echo) eq_refl) native_echo_run.
  all: by rewrite (call_selected relay_calls 5 [13] _ (NativeEntry Relay) eq_refl)
    native_relay_run (call_selected relay_calls 13 [] _ OtherEntry eq_refl) native_external_run.
Qed.

Lemma outer_parameter_effect c w :
  effect_at (parameter_call (reserved_report 7) relay_calls (outer_packet c))
    w (outer_expected c w).1 (outer_expected c w).2.
Proof.
  intros out u. have Hplan := outer_plan c. destruct c.
  all: try (rewrite (parameter_accepted _ _ _ _ _ Hplan); first [apply relay_effect|apply outer_alias_key]).
  all: rewrite (parameter_rejected _ _ _ Hplan).
  all: split; [by intros (e & -> & -> & ->)|intros [-> ->]; by exists 7].
Qed.
