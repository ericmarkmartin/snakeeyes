From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Lookup
  ExceptionFilter Methods MethodArithmetic AttributeHook HookOverride.

(* The descriptor has a separate owner outside this lookup. The
   temporary gets dropped, but class replacement does not retire
   the object. Its record remains available to every suspended frame. *)
Definition retained_hooks : attribute_hooks hook_world nat unit unit := {|
  hook_methods := switching_methods;
  default_wrapper := default_wrapper switching_hooks;
  default_probe := default_probe switching_hooks;
  missing_primary := missing_primary switching_hooks;
  release_hook := λ d err w after, after = hook_record w (DropDescriptor d err)
|}.
Definition retained_lookup base := hook_lookups retained_hooks base (λ _ x, Nat.eqb x 2).
Definition retained_success := hook_record hook_returned (DropDescriptor 4 None).
Definition primary_error := hook_release (hook_primary_phase hook_start) 3 (Some tt).
Definition retained_error := hook_record primary_error (DropDescriptor 4 (Some tt)).

Lemma retained_first :
  effect_at (get (retained_lookup plain_hooks) Attribute 2 6) hook_start (Returned 6) retained_success.
Proof.
  intros out after. change (hook_read retained_hooks plain_hooks 2 6 hook_start out after <->
    out = Returned 6 ∧ after = retained_success).
  have Hprimary : effect_at (primary_probe retained_hooks plain_hooks 2 6)
    hook_start (Returned None) (hook_cleared hook_start) := switching_primary hook_start.
  rewrite (fallback_on_miss retained_hooks plain_hooks 4 2 6 hook_start _ _ _ eq_refl Hprimary).
  eapply (cleanup_at _ _ _ _ _ hook_returned); last by intros.
  eapply chain_success_at; first exact switching_bind.
  eapply (cleanup_at _ _ _ _ _ (hook_invoke hook_bound 8 [6])); by intros.
Qed.

Lemma primary_unrelated base :
  is_missing base Attribute tt = false ->
  effect_at (primary_probe switching_hooks base 2 6) hook_start (Raised tt) primary_error.
Proof.
  intros Hmissing.
  have Herr : effect_at
    (optional_result (cleanup (release_hook switching_hooks) 3
      (selected_call switching_methods [6] 3 2))) hook_start (Raised tt) primary_error.
  { apply chain_error_at. eapply (cleanup_at _ _ _ _ _ (hook_primary_phase hook_start)).
    - intros out after. rewrite (direct_call switching_methods [6] 3 2 hook_start out after
        (Target 3 (Some 2)) eq_refl).
      eapply (cleanup_at _ _ _ _ _ (hook_invoke hook_start 3 [2;6])); by intros.
    - by intros. }
  intros out after.
  rewrite (primary_custom switching_hooks base 2 6 hook_start 3 eq_refl eq_refl).
  rewrite /custom_primary /catch_missing.
  by rewrite (filter_at _ _ _ _ _ _ _ _ Herr) /filter_result Hmissing.
Qed.

Lemma retained_failure base :
  is_missing base Attribute tt = false ->
  effect_at (get (retained_lookup base) Attribute 2 6) hook_start (Raised tt) retained_error.
Proof.
  intros Hmissing.
  apply (fallback_skipped_error retained_hooks base 4 2 6 hook_start tt
    primary_error retained_error); [done| |by intros].
  exact (primary_unrelated base Hmissing).
Qed.
