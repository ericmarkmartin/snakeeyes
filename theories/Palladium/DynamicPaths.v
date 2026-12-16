From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop HookOverride RetainedHook
  CallStack CallExecution NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionRelayHook FrameControl StackWP StackProgram StackCallbacks
  ServiceUse ServiceFrame FutureFrame FutureProgram FutureOperands
  DynamicName DynamicLookup DynamicCalls.

Definition field_only (use : service_use nat) :=
  match use with AttributeRead 2 6 => true | _ => false end.

Definition name_subset fails := stack_program name_route
  (restrict_runtime field_only (name_full fails)) name_bodies 7.

Section Registry.
  Variable fails : bool.
  Variable allow : service_use nat -> bool.
  Hypothesis Hallow : allow (AttributeRead 2 6) = true.
  Local Notation full := (name_full fails).
  Local Notation small := (restrict_runtime allow full).
  Local Notation native := (callbacks (reject_call 7)).

  Theorem name_paths :
    path_registry name_route name_bodies native full small.
  Proof.
    intros key f xs w H. apply name_entry in H as [-> ->]. destruct key.
    - exists name_code. split; first exact dynamic_checked. unfold name_code.
      eapply path_local with (v:=ObjectValue 2); first done.
      eapply path_local with (v:=ObjectValue 10); first done.
      eapply path_local with (v:=ObjectValue 11); first done.
      eapply path_request with (f:=10) (xs:=[11]) (stack:=[ObjectValue 2]).
      intros y t Hr. apply (relay_name_at fails) in Hr as [Hy ->].
      destruct fails; first done. injection Hy as ->.
      (* The receiver was already saved before the callback. Only
         now can the service planner determine the second operand. *)
      eapply path_scan with (uses:=[AttributeRead 2 6]); first done.
      by rewrite /= Hallow.
    - exists read_code. split; first done.
      eapply path_scan with (uses:=[AttributeRead 2 6]); first done.
      by rewrite /= Hallow.
  Qed.
End Registry.

Theorem name_steps fails f xs w n κ ρ :
  nsteps (Λ:=stack_language (name_subset fails)) n ([Dispatching f xs []],(w,None)) κ ρ <->
  nsteps (Λ:=stack_language (name_program fails)) n ([Dispatching f xs []],(w,None)) κ ρ.
Proof.
  symmetry. exact (path_steps _ _ _ _ _ (name_paths fails field_only eq_refl) f xs w n κ ρ).
Qed.

Theorem name_subset_at fails :
  effect_at (call (stack_semantics (name_subset fails)) 13 name_args)
    hook_start (name_answer fails) (name_final fails).
Proof.
  intros out after. rewrite -(path_calls _ _ _ _ _ (name_paths fails field_only eq_refl)).
  exact (dynamic_call_at fails out after).
Qed.
