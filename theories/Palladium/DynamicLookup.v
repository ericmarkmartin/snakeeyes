From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup Text
  Methods MethodArithmetic AttributeHook HookOverride RetainedHook.
From SnakeEyes.Palladium Require Import ExpressionHook DynamicName.

(* Another owner retains the old descriptor. Every subsequent
   fallback reads the replacement from the mutated class. *)
Definition retained_reread w :=
  hook_record (hook_record (hook_invoke (hook_cleared w) 5 [2;6])
    (DropTarget 5 None)) (DropDescriptor 5 None).

Lemma retained_second events :
  let w := HookWorld HookReplaced events in
  effect_at (get (retained_lookup plain_hooks) Attribute 2 6) w
    (Returned 2) (retained_reread w).
Proof.
  intros w out after. change (hook_read retained_hooks plain_hooks 2 6 w out after <->
    out = Returned 2 ∧ after = retained_reread w).
  have Hprimary : effect_at (primary_probe retained_hooks plain_hooks 2 6)
    w (Returned None) (hook_cleared w) := switching_primary w.
  rewrite (fallback_on_miss retained_hooks plain_hooks 5 2 6 w _ _ _ eq_refl Hprimary).
  eapply (cleanup_at _ _ _ _ _ (hook_record (hook_invoke (hook_cleared w) 5 [2;6])
    (DropTarget 5 None))); last by intros.
  intros v last. rewrite (direct_call switching_methods [6] 5 2 _ v last
    (Target 5 (Some 2)) eq_refl).
  eapply (cleanup_at _ _ _ _ _ (hook_invoke (hook_cleared w) 5 [2;6])); by intros.
Qed.

Definition fetch_result (fails : bool) : api_result nat unit :=
  if fails then Raised tt else Returned 6.
Definition fetch_world (fails : bool) := if fails then retained_error else retained_success.
Definition name_answer (fails : bool) : api_result nat nat :=
  if fails then Raised 7 else Returned 2.
Definition name_final (fails : bool) :=
  if fails then retained_error else retained_reread retained_success.

Lemma fetch_lookup fails :
  effect_at (get (name_lookup fails) Attribute 2 6) hook_start
    (fetch_result fails) (fetch_world fails).
Proof. destruct fails; [by apply retained_failure|apply retained_first]. Qed.

Lemma fetch_spelling y t :
  get (name_lookup false) Attribute 2 6 hook_start (Returned y) t ->
  valid_text field_key ∧ Text.payload field_strings t y = Some field_key.
Proof.
  intros H. apply retained_first in H as [[= ->] _]. exact (proj2 (field_literal t)).
Qed.

Example replacement_persists fails : hook_stage (name_final fails) = HookReplaced.
Proof. by destruct fails. Qed.
