From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods MethodLookup
  VectorArguments VectorCall VectorForward ForwardCall VectorCases StackCall ArgumentStack.

(* The exact same five explicit arguments first fit locally and then
   require a six-word allocation after the descriptor replaces itself. *)
Definition five_args := VectorArgs [6;6;6;6;6] [].
Definition six_args := method_input 6 five_args.
Definition six_self := VectorArgs [4;4;4;4;4;4] [].
Definition bound_after mode := after_function (Target 4 None) five_args (vm_initial mode).
Definition rebound_world := bound_after VectorSuccess.
Definition unbound_release err w := vector_log w (ReleaseFunction (Target 4 (Some 6)) err).
Definition boundary_answer mode :=
  match mode with GetterRaises => Raised GetterError | _ => function_answer mode five_args end.
Definition boundary_after mode :=
  match mode with GetterRaises => vm_initial mode | _ => bound_after mode end.

Section Boundary.
  Variable mem : stack_memory vector_world vector_error.
  Definition six_call := invoke_stack vm mem FunctionEntry [4;4;4;4;4;4;4].
  Definition five_call := invoke_stack vm mem MethodEntry [6;9;6;6;6;6;6].

  Lemma first_five mode :
    effect_at five_call (before_vector mode) (boundary_answer mode) (boundary_after mode).
  Proof.
    change (effect_at (chain (lookup_method vm 6 9) (pass_target vm (buffered vm mem) 6 five_args))
      (before_vector mode) (boundary_answer mode) (boundary_after mode)).
    have Hget := getter_method 6 mode (or_introl (eq_refl _)).
    destruct mode.
    - apply (chain_success_at _ _ (4,false) _ (vm_initial VectorSuccess)); first exact Hget.
      exact (vm_forward 6 false five_args (vm_initial VectorSuccess)).
    - by apply chain_error_at.
    - apply (chain_success_at _ _ (4,false) _ (vm_initial FunctionRaises)); first exact Hget.
      exact (vm_forward 6 false five_args (vm_initial FunctionRaises)).
  Qed.

  Lemma second_five out after :
    five_call rebound_world out after <->
    cleanup (drop_target vm_methods) (Target 4 (Some 6))
      (using_area mem 6 (direct vm 4 six_args)) rebound_world out after.
  Proof.
    exact (chain_at (lookup_method vm 6 9) (pass_target vm (buffered vm mem) 6 five_args)
      (4,true) rebound_world rebound_world (projected_method vm_attrs vm_lookup 6 9 rebound_world 4 true (eq_refl _))
      out after).
  Qed.

  Lemma six_error w e mid :
    effect_at (reserve mem 6) w (Raised e) mid ->
    effect_at six_call w (Raised e) mid.
  Proof. exact (area_error mem 6 (direct vm 4 six_self) w e mid (Nat.lt_succ_diag_r _)). Qed.

  Lemma second_error e mid :
    effect_at (reserve mem 6) rebound_world (Raised e) mid ->
    effect_at five_call rebound_world (Raised e) (unbound_release (Some e) mid).
  Proof.
    intros Herror out after. rewrite second_five.
    exact (cleanup_at _ (drop_target vm_methods) _ _ _ _ _
      (area_error mem 6 (direct vm 4 six_args) rebound_world e mid (Nat.lt_succ_diag_r _) Herror)
      (λ _, iff_refl _) out after).
  Qed.

  (* The allocator can change the observable world. Use the mode at
     callback entry and release the buffer with its actual pending error. *)
  Lemma six_buffered args w mid last :
    effect_at (reserve mem 6) w (Returned tt) mid ->
    (∀ after, free mem 6 (pending (function_answer (vector_scenario mid) args))
      (vector_log mid (FunctionArgs args)) after <-> after = last) ->
    effect_at (using_area mem 6 (direct vm 4 args)) w
      (function_answer (vector_scenario mid) args) last.
  Proof.
    intros Hreserve Hfree.
    apply (chain_success_at (reserve mem 6) (λ _, cleanup (free mem) 6 (direct vm 4 args))
      tt w mid); first done.
    exact (cleanup_at _ (free mem) 6 _ _ _ _ (vm_function mid args) Hfree).
  Qed.

  Lemma second_buffered mid last :
    effect_at (reserve mem 6) rebound_world (Returned tt) mid ->
    (∀ after, free mem 6 (pending (function_answer (vector_scenario mid) six_args))
      (vector_log mid (FunctionArgs six_args)) after <-> after = last) ->
    let out := function_answer (vector_scenario mid) six_args in
    effect_at five_call rebound_world out (unbound_release (pending out) last).
  Proof.
    intros Hreserve Hfree answer out after. rewrite second_five.
    exact (cleanup_at _ (drop_target vm_methods) _ _ _ _ _
      (six_buffered six_args rebound_world mid last Hreserve Hfree) (λ _, iff_refl _) out after).
  Qed.
End Boundary.
