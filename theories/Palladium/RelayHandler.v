From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop ExceptionStack
  NativeExamples NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import StackProgram SavedGlobalModel SavedGlobalProgram
  RelayBinding RelayResult HandlerControl HandlerProjection.

(* The same exception can be returned as a value by a native entry,
   passed to outer (which now resolves Echo), or called by Relay. The
   registry rejects calls to 7 and installs its reserved exception 7. *)
Inductive rescue := ReturnCaught | CallCaught | ReenterOuter.
Definition handler_id k :=
  match k with ReturnCaught => 8 | CallCaught => 5 | ReenterOuter => 10 end.
Definition handler_answer k : api_result nat nat :=
  match k with CallCaught => Raised 7 | _ => Returned 7 end.
Definition rescue_result w k :=
  match relay_answer w with
  | Returned y => Returned y
  | Raised _ => handler_answer k
  end.

(* Two enclosing slots already hold the same identity as the new
   exception. An empty current slot inherits it. *)
Definition prior_scope := Handlers None [Some 7;None;Some 7].

Lemma handler_effect k :
  effect_at (call relay_calls (handler_id k) [7]) EchoInstalled (handler_answer k) EchoInstalled.
Proof.
  intros out after.
  have Hecho : call relay_calls 8 [7] EchoInstalled out after <->
      out = Returned 7 ∧ after = EchoInstalled.
  { by rewrite (call_selected relay_calls 8 [7] EchoInstalled (NativeEntry Echo) eq_refl)
      native_echo_run. }
  destruct k; first done.
  - cbn [handler_id handler_answer].
    by rewrite (call_selected relay_calls 5 [7] EchoInstalled (NativeEntry Relay) eq_refl)
      native_relay_run (call_selected relay_calls 7 [] EchoInstalled OtherEntry eq_refl)
      native_external_run.
  - cbn [handler_id handler_answer].
    rewrite (resolved_relay relay_dispatch binding_api (callbacks (reject_call 7)) 7 EchoInstalled
      8 EchoInstalled eq_refl (target_at EchoInstalled)). apply Hecho.
Qed.

Lemma rescue_effect s k w :
  effect_at (handled_call (λ _, relay_calls) s 10 [3] (handler_id k))
    w (rescue_result w k) EchoInstalled.
Proof.
  intros out after.
  rewrite (handled_after (λ _, relay_calls) s _ _ _ _ _ _ (relay_effect w)).
  destruct w; [done|apply handler_effect|done].
Qed.
