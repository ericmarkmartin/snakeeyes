From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct PrivateExample StackProgram
  KeywordExtension KeywordExpression DefaultModel DefaultProgram DefaultMembers DefaultResults
  DefaultPath.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds CallbackProjection
  KeywordCallbacks.

Local Open Scope nat_scope.

Definition default_increment (x : nat) (v : default_world * list nat) := (v.1,x :: v.2).
Definition default_log (phase : option bool) log :=
  match phase with None => 12 :: log | Some _ => log end.
Definition default_frames (phase : option bool) := match phase with None => 1 | Some _ => 0 end.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation log_type := (list nat).
  Local Notation world := ((default_world * log_type) * state)%type.
  Local Notation lifted := (extended_api (Aux:=log_type) default_api).
  Local Notation strings := (extend_text state (extend_text log_type default_strings)).
  Local Notation declaration := (λ v : world, default_signature (erase v)).
  Local Notation choose := (method_select (Aux:=log_type) extension_dispatch).
  Local Notation fail := (extended_fallback (Aux:=log_type) (reject_call (W:=default_world) 7)).
  Local Notation host := (frame_services lifted default_bodies strings declaration 7).
  Local Notation native := (methods ptr syms default_increment fail).
  Definition compiled_defaults := generated_services extension_dispatch default_api default_bodies
    default_strings default_signature 7 ptr syms default_increment.
  Local Notation m := (stack_semantics compiled_defaults).
  Local Notation initial phase := ((false,phase) : default_world).

  (* Leave the method call relational while proving the two getter
     effects, the tuple assignment and the reachability of Echo. *)
  Lemma default_history_prefix phase (log : log_type) σ :
    ∀ out t, call m 10 [3] ((initial phase,log),σ) out t <->
      match phase with
      | Some false => out = Raised 7 ∧ t = (((true,phase),log),σ)
      | Some true => out = Raised 7 ∧ t = ((initial phase,log),σ)
      | None => call m 5 [12] ((initial phase,log),σ) out t
      end.
  Proof.
    apply (default_path lifted strings declaration choose native phase ((initial phase,log),σ)
      (((true,phase),log),σ) ((initial phase,log),σ)); first done.
    - exact (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log
        (change_defaults (initial phase)))).
    - intros _. split; first done. split.
      + rewrite (extended_keyword_request state (extend_text log_type default_strings)
          (λ v, default_signature v.1)) (extended_keyword_request log_type default_strings
          default_signature). apply new_default_selected.
      + split; first done. exact (extend_effect_at _ _ _ _ σ
          (extend_effect_at _ _ _ _ log (change_defaults (true,phase)))).
  Qed.

  (* Neither exception path even enters a native body. The success
     path enters generated client_echo once and retains identity 12. *)
  Theorem default_history phase log :
    call_bound syms (call m 10 [3]) (initial phase,log) (default_frames phase)
      (output_default phase) (final_default phase,default_log phase log).
  Proof.
    have Hpath := default_history_prefix phase log.
    destruct phase as [[|]|].
    - by apply bound_local.
    - by apply bound_local.
    - apply (bound_redirect _ _ (call m 5 [12]) _ (initial None,log)); first done.
      by apply (bound_echo choose host ptr syms default_increment fail).
  Qed.
End History.
